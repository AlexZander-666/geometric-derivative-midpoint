#!/usr/bin/env python3
"""Push a reviewed, mechanically verified commit without force; verify remote receipt.

The user has authorized proof synchronization. This script does not create public
releases, journal submissions, messages, or new repositories. Review records are
traceability records, not proof that a human or model actually performed a review.
"""
import argparse,json,re,subprocess
from pathlib import Path
from lean_release_gate import sha256,Blocked,read_json_bound,committed_file,precheck,audit_source,axiom_reports

def git(repo,*args):
    p=subprocess.run(['git','-C',str(repo),*args],text=True,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=180)
    if p.returncode:raise Blocked('Git operation failed: '+args[0]+' (inspect local Git diagnostics)')
    return p.stdout.strip()

def verify_gate_artifacts(path,gate,manifest):
    """Check receipt consistency. This is not a signature or compiler attestation."""
    if gate.get('full_declaration_type_checked') is not True:raise Blocked('A full declaration-type check is required; rerun the current gate')
    folder=path.resolve().parent
    audit,checked=audit_source(manifest)
    source=folder/'AuditGate.lean'
    if not source.is_file() or source.read_bytes()!=audit.encode() or sha256(source)!=gate.get('audit_source_sha256'):
        raise Blocked('Generated Lean audit source is missing or differs from this specification')
    commands=gate.get('commands',[])
    if not isinstance(commands,list) or not commands:raise Blocked('Mechanical command records are missing')
    logs={}
    for command in commands:
        name=command.get('log_file','')
        if not isinstance(name,str) or not name or Path(name).name!=name or name in logs:raise Blocked('Invalid or duplicate mechanical log path')
        log=folder/name
        if log.is_symlink() or not log.is_file() or command.get('exit_code')!=0 or sha256(log)!=command.get('log_sha256'):
            raise Blocked('Mechanical command log failed integrity check: '+name)
        logs[name]=command
    required={'lean-version.log','build.log','spec-and-axioms.log','git-final-head.log','git-final-status.log'}
    if not required<=logs.keys():raise Blocked('Mechanical gate did not record every required stage')
    if logs['build.log'].get('argv')!=['lake','build']+manifest.get('build_targets',[]):raise Blocked('Build command does not match the manifest')
    argv=logs['spec-and-axioms.log'].get('argv',[])
    if len(argv)!=5 or argv[:4]!=['lake','env','lean','-DwarningAsError=true'] or Path(argv[-1]).name!='AuditGate.lean':
        raise Blocked('The specification was not checked by the required Lean command')
    output=(folder/'spec-and-axioms.log').read_text()
    if axiom_reports(output,checked)!=gate.get('axioms'):raise Blocked('Axiom receipt differs from the actual verification log')
    for i,item in enumerate(manifest['declarations']):
        if output.splitlines().count('GATE_TYPE_MATCH:'+item['lean_name']+':AuditGate.spec_'+str(i))!=1:
            raise Blocked('Full-type verification marker is missing or duplicated')
    if (folder/'git-final-head.log').read_text().strip()!=manifest['commit'] or (folder/'git-final-status.log').read_text().strip():
        raise Blocked('Final Git evidence does not identify the clean reviewed commit')

def main():
    ap=argparse.ArgumentParser()
    for name in ('repo','manifest','gate','review-a','review-b','paper','out'):ap.add_argument('--'+name,required=True,type=Path)
    ap.add_argument('--remote',default='origin');ap.add_argument('--branch',required=True)
    a=ap.parse_args();receipt={'status':'BLOCKED','remote_verified':False,'push_attempted':False}
    try:
        if a.out.resolve().is_relative_to(a.repo.resolve()) or a.out.resolve() in {p.resolve() for p in (a.manifest,a.gate,a.review_a,a.review_b,a.paper)}:
            receipt['reason']='Push receipt must be outside the worktree and must not overwrite an input'
            print(json.dumps(receipt,ensure_ascii=False));return 2
        a.out.parent.mkdir(parents=True,exist_ok=True)
        if not re.fullmatch(r'[A-Za-z0-9_.-]+',a.remote) or a.remote.startswith('-'):raise Blocked('Invalid remote name')
        git(a.repo,'check-ref-format','refs/heads/'+a.branch)
        manifest,mh=read_json_bound(a.manifest);gate,gh=read_json_bound(a.gate)
        commit=manifest['commit']
        if gate.get('status')!='MECHANICAL_PASS' or gate.get('commit')!=commit or gate.get('manifest_sha256')!=mh:raise Blocked('Mechanical evidence does not bind this exact manifest and commit')
        project,files=precheck(manifest,a.repo.resolve())
        if gate.get('source_files')!=files:raise Blocked('Reviewed source-file list or bytes differ from the mechanical gate')
        selected=sorted({x['path'] for x in files}|set(manifest['lock_files_sha256']))
        if gate.get('committed_inputs')!=[committed_file(a.repo,commit,project/rel) for rel in selected]:
            raise Blocked('Source inputs do not match the exact committed blobs verified by the gate')
        paper=committed_file(a.repo,commit,a.paper);ph=paper['sha256']
        verify_gate_artifacts(a.gate,gate,manifest)
        if git(a.repo,'rev-parse','HEAD')!=commit or git(a.repo,'status','--porcelain','--untracked-files=all'):raise Blocked('Source HEAD or worktree has changed since verification')
        expected=manifest.get('repository_url')
        actual=git(a.repo,'remote','get-url','--all',a.remote).splitlines()
        push_urls=git(a.repo,'remote','get-url','--push','--all',a.remote).splitlines()
        if not isinstance(expected,str) or not expected or expected.startswith('-') or actual!=[expected] or push_urls!=[expected]:
            raise Blocked('Exactly one fetch URL and one push URL must equal the approved repository_url')
        reviewers=[];review_hashes=[]
        for path in (a.review_a,a.review_b):
            review,rh=read_json_bound(path)
            if review.get('verdict')!='PASS' or review.get('unresolved_blockers')!=[]:raise Blocked('Semantic review is missing or has blockers')
            if review.get('source_commit')!=commit or review.get('spec_manifest_sha256')!=mh or review.get('paper_sha256')!=ph:raise Blocked('Semantic review belongs to different source/spec/paper bytes')
            reviewer=review.get('reviewer_id','')
            if not reviewer or reviewer in manifest.get('proof_author_ids',[]):raise Blocked('Reviewer must be identified and independent of proof author')
            if not review.get('evidence_reference') or review.get('definition_match') is not True or review.get('quantifier_match') is not True:raise Blocked('Review lacks explicit semantic checks and actual evidence reference')
            reviewers.append(reviewer)
            review_hashes.append(rh)
        if len(set(reviewers))!=2:raise Blocked('Two distinct independent reviewers are required')
        if manifest.get('novelty_status') not in ('KNOWN_FORMALIZATION','NOVELTY_REVIEWED'):raise Blocked('Classify novelty/attribution before publishing a mathematical claim')
        # No force, no branch deletion, and no modification to a remote visibility setting.
        receipt['push_attempted']=True
        # Use the approved URL itself after checking both configured endpoints.
        # Suppress implicit tag/submodule pushes; retain repository policy hooks.
        git(a.repo,'push','--no-follow-tags','--recurse-submodules=no','--',expected,commit+':refs/heads/'+a.branch)
        line=git(a.repo,'ls-remote','--heads','--',expected,'refs/heads/'+a.branch)
        if len(line.splitlines())!=1 or line.split()!=[commit,'refs/heads/'+a.branch]:raise Blocked('Push outcome needs reconciliation; never blindly retry')
        receipt.update(status='PUSH_CONFIRMED',remote_verified=True,commit=commit,branch=a.branch,repository_url=expected,manifest_sha256=mh,paper_sha256=ph,paper_path=paper['path'],paper_git_blob=paper['git_blob'],gate_sha256=gh,review_sha256=review_hashes,reviewers=reviewers)
    except (Blocked,OSError,ValueError,KeyError,TypeError,AttributeError,subprocess.TimeoutExpired) as exc:
        receipt['reason']=str(exc)
        if receipt['push_attempted']:receipt['status']='RECONCILE_REQUIRED'
    a.out.write_text(json.dumps(receipt,ensure_ascii=False,indent=2)+'\n');print(json.dumps(receipt,ensure_ascii=False))
    return 0 if receipt['remote_verified'] else 2
if __name__=='__main__':raise SystemExit(main())
