#!/usr/bin/env python3
"""Fail-closed mechanical gate. It does not decide mathematical novelty or meaning.

Run only in a disposable, clean, pinned Git worktree. The report is written
outside that worktree. A STATIC_ONLY result never authorizes publication.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import tempfile
import time

ALLOW_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*\Z")
FORBIDDEN = re.compile(r'\b(sorry|admit|axiom|native_decide|implemented_by|unsafe)\b')

class Blocked(Exception):
    pass

def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def canonical_digest(obj):
    return hashlib.sha256(json.dumps(obj, ensure_ascii=False, sort_keys=True, separators=(',', ':')).encode()).hexdigest()

def read_json_bound(path):
    """Parse and hash the same bytes, even if a caller later replaces the file."""
    raw=Path(path).read_bytes()
    obj=json.loads(raw)
    if not isinstance(obj,dict):raise Blocked('Expected a JSON object: '+str(path))
    return obj,hashlib.sha256(raw).hexdigest()

def committed_file(repo,commit,path):
    """Require a regular tracked file whose current bytes equal the pinned blob."""
    repo=Path(repo).resolve();path=Path(path)
    if path.is_symlink():raise Blocked('A committed input must not be a symlink: '+str(path))
    path=path.resolve()
    if not path.is_relative_to(repo):raise Blocked('Input is outside the source worktree: '+str(path))
    rel=path.relative_to(repo).as_posix()
    tree=subprocess.run(['git','--literal-pathspecs','-C',str(repo),'ls-tree','-z',commit,'--',rel],
                        stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=30)
    records=[x for x in tree.stdout.split(b'\0') if x]
    if tree.returncode or len(records)!=1:raise Blocked('Input is not a single tracked file in the pinned commit: '+rel)
    head,sep,stored=records[0].partition(b'\t')
    fields=head.split()
    if not sep or stored.decode()!=rel or len(fields)!=3 or fields[0] not in (b'100644',b'100755') or fields[1]!=b'blob':
        raise Blocked('Input is not a regular committed blob: '+rel)
    blob=subprocess.run(['git','-C',str(repo),'cat-file','blob',commit+':'+rel],
                        stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=30)
    if blob.returncode or not path.is_file() or path.read_bytes()!=blob.stdout:
        raise Blocked('Current bytes differ from the pinned Git blob: '+rel)
    return {'path':rel,'git_blob':fields[2].decode(),'sha256':hashlib.sha256(blob.stdout).hexdigest()}

def checkout_state(path,commit):
    """Reject dirty, sparse, or assume-unchanged dependency source checkouts."""
    path=Path(path).resolve()
    def git(*args):
        result=subprocess.run(['git','-C',str(path),*args],stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=60)
        if result.returncode:raise Blocked('Cannot inspect the locked checkout: '+str(path))
        return result.stdout
    if Path(git('rev-parse','--show-toplevel').decode().strip()).resolve()!=path:
        raise Blocked('Dependency directory is not its own Git checkout: '+str(path))
    if git('rev-parse','HEAD').decode().strip()!=commit:raise Blocked('Dependency HEAD differs from its pinned revision: '+str(path))
    if git('status','--porcelain','--untracked-files=all').strip():raise Blocked('Dependency checkout is not clean: '+str(path))
    flags=git('ls-files','-v','-z').split(b'\0')
    if any(row and (row[:1].islower() or row[:1]==b'S') for row in flags):
        raise Blocked('Sparse/assume-unchanged checkout hides source state: '+str(path))
    return {'commit':commit,'clean':True}

def dependency_states(project,allow_missing=False):
    lock=json.loads((project/'lake-manifest.json').read_text())
    directory=contained(project,lock.get('packagesDir','.lake/packages'))
    result=[]
    for package in lock.get('packages',[]):
        name=package.get('name','')
        if not isinstance(name,str) or not re.fullmatch(r'[A-Za-z0-9_.-]+',name) or name in ('.','..'):
            raise Blocked('Unsupported dependency package name')
        folder=contained(directory,name)
        if not folder.exists() and allow_missing:continue
        result.append({'name':name,'path':folder.relative_to(project).as_posix(),**checkout_state(folder,package['rev'])})
    return result

def lean_string(text):
    if any(ord(c)<32 and c not in '\n\r\t' for c in text):raise Blocked('Control character in Lean specification')
    return '"'+text.replace('\\','\\\\').replace('"','\\"').replace('\n','\\n').replace('\r','\\r').replace('\t','\\t')+'"'

def audit_source(manifest):
    """Use Lean's term parser, not raw command interpolation, for specifications.

    Comparing both closed declaration types also prevents elaboration from silently
    specializing an implicit parameter. Universe parameters are aligned by position;
    an unsupported/order-mismatched specification is blocked, never weakened.
    """
    audit=['import Lean']+['import '+x for x in manifest['imports']]
    audit+=['set_option warningAsError true','set_option autoImplicit false',
            'set_option pp.explicit true','set_option pp.universes true',
            'set_option pp.fullNames true','set_option pp.proofs false',
            'open Lean Elab Command Meta']
    checked=[]
    for i,item in enumerate(manifest['declarations']):
        name=item['lean_name'];spec='AuditGate.spec_'+str(i)
        text=lean_string(item['expected_type'])
        audit.append(f'''run_cmd do
  let parsed ← match Parser.runParserCategory (← getEnv) `term {text} with
    | .ok stx => pure stx
    | .error err => throwError "Invalid expected_type: {{err}}"
  let expected : TSyntax `term := ⟨parsed⟩
  let target := mkIdent `{name}
  let spec := mkIdent `{spec}
  elabCommand (← `(command| theorem $spec:ident : $expected:term := @$target:ident))
  let actualInfo ← getConstInfo `{name}
  let specInfo ← getConstInfo `{spec}
  unless actualInfo.levelParams.length == specInfo.levelParams.length do
    throwError "Universe-parameter count mismatch for {name}"
  let specType := specInfo.type.instantiateLevelParams specInfo.levelParams
    (actualInfo.levelParams.map Level.param)
  liftTermElabM do
    unless ← isDefEq actualInfo.type specType do
      throwError "Full declaration type mismatch for {name}"
  logInfo "GATE_TYPE_MATCH:{name}:{spec}"

#check @{name}
set_option pp.universes false in
#print axioms {name}
set_option pp.universes false in
#print axioms {spec}''')
        checked.extend([name,spec])
    return '\n\n'.join(audit)+'\n',checked

def lean_code(text):
    """Mask nested comments and strings for the lexical precheck only."""
    out=[];i=0;depth=0;string=False
    while i<len(text):
        if depth:
            if text.startswith('/-',i):depth+=1;out.extend('  ');i+=2
            elif text.startswith('-/',i):depth-=1;out.extend('  ');i+=2
            else:out.append('\n' if text[i]=='\n' else ' ');i+=1
        elif string:
            if text[i]=='\\' and i+1<len(text):out.extend('  ');i+=2
            elif text[i]=='"':string=False;out.append(' ');i+=1
            else:out.append('\n' if text[i]=='\n' else ' ');i+=1
        elif text.startswith('/-',i):depth=1;out.extend('  ');i+=2
        elif text.startswith('--',i):
            j=text.find('\n',i);j=len(text) if j<0 else j
            out.extend(' '*(j-i));i=j
        elif text[i]=='"':string=True;out.append(' ');i+=1
        else:out.append(text[i]);i+=1
    if depth or string:raise Blocked('Unclosed comment/string in source precheck')
    return ''.join(out)

def axiom_reports(text,names):
    reports={}
    for name in names:
        # Lean emits a single quoted declaration name. Unknown output is a failure.
        pat=r"^'"+re.escape(name)+r"'[ \t]+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)[ \t]*$"
        hits=list(re.finditer(pat,text,re.M))
        if len(hits)!=1:raise Blocked('Missing or duplicate axiom report for '+name)
        body=hits[0].group(1)
        axioms=set() if body is None else {x.strip() for x in body.replace('\n',' ').split(',') if x.strip()}
        if not axioms<=ALLOW_AXIOMS:raise Blocked('Unapproved transitive axioms for '+name+': '+repr(sorted(axioms-ALLOW_AXIOMS)))
        reports[name]=sorted(axioms)
    if 'sorryAx' in text:raise Blocked('sorryAx appears in verification output')
    return reports

def run(argv,cwd,log,timeout):
    start=time.time()
    with Path(log).open('wb') as fh:
        try:
            proc=subprocess.Popen(argv,cwd=cwd,stdout=fh,stderr=subprocess.STDOUT,start_new_session=True)
        except OSError as exc:raise Blocked('Cannot start '+argv[0]+': '+str(exc)) from exc
        try:code=proc.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            os.killpg(proc.pid,signal.SIGTERM)
            try:proc.wait(timeout=10)
            except subprocess.TimeoutExpired:os.killpg(proc.pid,signal.SIGKILL);proc.wait()
            raise Blocked('Command timed out; only its owned process group was stopped: '+repr(argv))
    output=Path(log).read_text(errors='replace')
    if code:raise Blocked('Command failed ('+str(code)+'): '+repr(argv)+'; log '+str(log))
    return output,{'argv':argv,'exit_code':code,'seconds':round(time.time()-start,3),'log_file':Path(log).name,'log_sha256':sha256(log)}

def contained(root,rel):
    if Path(rel).is_absolute():raise Blocked('Expected a repository-relative path: '+rel)
    p=(root/rel).resolve()
    if not p.is_relative_to(root):raise Blocked('Path escapes worktree: '+rel)
    return p

def precheck(manifest,repo):
    if manifest.get('schema_version')!=1:raise Blocked('Unsupported manifest schema')
    if not re.fullmatch(r'[0-9a-f]{40}',manifest.get('commit','')):raise Blocked('A complete immutable commit SHA is required')
    if not isinstance(manifest.get('claim_id'),str) or not manifest['claim_id'].strip():raise Blocked('claim_id is required')
    authors=manifest.get('proof_author_ids',[])
    if not isinstance(authors,list) or not authors or any(not isinstance(x,str) or not x.strip() for x in authors):
        raise Blocked('Explicit nonempty proof_author_ids are required for independent review')
    project=contained(repo,manifest.get('project_root','.'))
    if not project.is_dir():raise Blocked('Project directory is missing')
    claims=manifest.get('declarations',[])
    if not isinstance(claims,list) or not claims or any(not isinstance(x,dict) for x in claims):raise Blocked('A nonempty declaration-object list is required')
    names=[]
    for item in claims:
        name=item.get('lean_name','')
        if not IDENT.fullmatch(name):raise Blocked('Unsupported declaration name: '+name)
        if name in names:raise Blocked('Duplicate declaration: '+name)
        names.append(name)
        typ=item.get('expected_type','')
        if not isinstance(typ,str) or not typ.strip():raise Blocked('Independent expected_type is missing: '+name)
        if item.get('unresolved_assumptions')!=[]:raise Blocked('Unresolved assumptions must be explicitly empty: '+name)
        if any(not isinstance(item.get(key),str) or not item[key].strip() for key in ('paper_statement','definition_correspondence')):
            raise Blocked('Paper statement and definition correspondence are required: '+name)
    imports=manifest.get('imports',[])
    if not isinstance(imports,list) or not imports or any(not isinstance(x,str) or not IDENT.fullmatch(x) for x in imports):raise Blocked('Explicit valid imports are required')
    locks=manifest.get('lock_files_sha256',{})
    if not isinstance(locks,dict) or any(not isinstance(v,str) or not re.fullmatch(r'[0-9a-f]{64}',v) for v in locks.values()):raise Blocked('Every lock digest must be a complete lowercase SHA-256')
    if 'lean-toolchain' not in locks or 'lake-manifest.json' not in locks:raise Blocked('Toolchain and dependency manifest hashes are required')
    lakefiles=[name for name in ('lakefile.lean','lakefile.toml') if (project/name).is_file()]
    if not lakefiles or any(name not in locks for name in lakefiles):raise Blocked('Every present Lake configuration must be hashed in lock_files_sha256')
    for rel,digest in locks.items():
        p=contained(project,rel)
        if not p.is_file() or sha256(p)!=digest:raise Blocked('Lock file does not match: '+rel)
    expected=manifest.get('toolchain','')
    if not expected or (project/'lean-toolchain').read_text().strip()!=expected:raise Blocked('Toolchain line does not match')
    packages=json.loads((project/'lake-manifest.json').read_text()).get('packages',[])
    for package in packages:
        if package.get('type')=='git' and not re.fullmatch(r'[0-9a-f]{40}',package.get('rev','')):
            raise Blocked('Unpinned Git dependency: '+str(package.get('name')))
        if package.get('type') not in ('git',):
            raise Blocked('Non-Git dependency needs explicit source audit/adapter: '+str(package.get('name')))
    files=[];violations=[]
    for p in sorted(project.rglob('*.lean')):
        rel=p.relative_to(project)
        if any(s in ('.lake','.git') for s in rel.parts):continue
        # Reject source symlinks that pull in an unrecorded tree.
        if p.is_symlink():raise Blocked('Symlinked Lean source needs an explicit audited adapter: '+str(rel))
        code=lean_code(p.read_text())
        for match in FORBIDDEN.finditer(code):
            violations.append({'file':str(rel),'line':code.count('\n',0,match.start())+1,'token':match.group(0)})
        files.append({'path':str(rel),'sha256':sha256(p)})
    if not files:raise Blocked('No project Lean source found')
    if violations:raise Blocked('Forbidden project-source tokens: '+json.dumps(violations,ensure_ascii=False))
    return project,files

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--manifest',required=True,type=Path)
    ap.add_argument('--repo',required=True,type=Path)
    ap.add_argument('--out',required=True,type=Path)
    ap.add_argument('--static-only',action='store_true')
    ap.add_argument('--timeout',type=int,default=3600)
    args=ap.parse_args()
    repo=args.repo.resolve();out=args.out.resolve()
    if out.is_relative_to(repo):raise SystemExit('--out must be outside the source worktree')
    out.mkdir(parents=True,exist_ok=True)
    report={'status':'BLOCKED','publication_authorized':False,'scope':'mechanical checks only','started_at_utc':time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime()),'commands':[]}
    exit_code=2
    try:
        manifest,manifest_hash=read_json_bound(args.manifest)
        report.update(claim_id=manifest.get('claim_id'),manifest_sha256=manifest_hash,commit=manifest.get('commit'))
        project,files=precheck(manifest,repo)
        report['source_files']=files
        stdout,record=run(['git','rev-parse','HEAD'],repo,out/'git-head.log',30);report['commands'].append(record)
        if stdout.strip()!=manifest['commit']:raise Blocked('Worktree HEAD differs from the reviewed commit')
        stdout,record=run(['git','status','--porcelain','--untracked-files=all'],repo,out/'git-status.log',30);report['commands'].append(record)
        if stdout.strip():raise Blocked('Worktree is not clean; prepare a disposable worktree at the reviewed commit')
        selected=sorted({x['path'] for x in files}|set(manifest['lock_files_sha256']))
        report['committed_inputs']=[committed_file(repo,manifest['commit'],project/rel) for rel in selected]
        if args.static_only:
            report['status']='STATIC_ONLY';exit_code=0
        else:
            if not shutil.which('lake'):raise Blocked('lake is not available; no Lean build occurred')
            if os.environ.get('LEAN_PATH') or os.environ.get('LEAN_SRC_PATH'):raise Blocked('External Lean search paths require an explicitly audited adapter')
            if (project/'.lake').is_symlink():raise Blocked('A symlinked Lake directory requires an explicitly audited adapter')
            if (project/'.lake/build').exists():raise Blocked('Project build outputs already exist; use a fresh worktree for source-cold verification')
            dependency_states(project,allow_missing=True)
            output,record=run(['lake','env','lean','--version'],project,out/'lean-version.log',120);report['commands'].append(record)
            version=manifest['toolchain'].split(':')[-1].removeprefix('v')
            if not re.search(r'\b'+re.escape(version)+r'(?:\b|,)',output):raise Blocked('Actual Lean version does not match the pinned toolchain')
            targets=manifest.get('build_targets',[])
            if not isinstance(targets,list) or any(not isinstance(x,str) or x.startswith('-') for x in targets):raise Blocked('Invalid build_targets')
            _,record=run(['lake','build']+targets,project,out/'build.log',args.timeout);report['commands'].append(record)
            report['dependency_checkouts']=dependency_states(project)
            audit,checked=audit_source(manifest)
            with tempfile.TemporaryDirectory(prefix='lean-spec-gate-') as td:
                spec=Path(td)/'AuditGate.lean';spec.write_text(audit)
                shutil.copyfile(spec,out/'AuditGate.lean')
                output,record=run(['lake','env','lean','-DwarningAsError=true',str(spec)],project,out/'spec-and-axioms.log',args.timeout)
                report['commands'].append(record)
            report['axioms']=axiom_reports(output,checked)
            for i,item in enumerate(manifest['declarations']):
                marker='GATE_TYPE_MATCH:'+item['lean_name']+':AuditGate.spec_'+str(i)
                if output.splitlines().count(marker)!=1:raise Blocked('Missing or duplicate full-type check: '+item['lean_name'])
            report['full_declaration_type_checked']=True
            report['audit_source_sha256']=sha256(out/'AuditGate.lean')
            # Build/config scripts must not silently modify the reviewed sources/locks.
            for rel,digest in manifest['lock_files_sha256'].items():
                if sha256(contained(project,rel))!=digest:raise Blocked('Build mutated a pinned lock file: '+rel)
            for item in files:
                if sha256(project/item['path'])!=item['sha256']:raise Blocked('Build mutated a reviewed Lean source: '+item['path'])
            output,record=run(['git','status','--porcelain','--untracked-files=all'],repo,out/'git-final-status.log',30);report['commands'].append(record)
            if output.strip():raise Blocked('Build changed tracked or untracked source state')
            output,record=run(['git','rev-parse','HEAD'],repo,out/'git-final-head.log',30);report['commands'].append(record)
            if output.strip()!=manifest['commit']:raise Blocked('Build changed the reviewed HEAD')
            if [committed_file(repo,manifest['commit'],project/rel) for rel in selected]!=report['committed_inputs']:
                raise Blocked('Committed inputs changed during verification')
            if dependency_states(project)!=report['dependency_checkouts']:raise Blocked('Dependency checkouts changed during verification')
            report['status']='MECHANICAL_PASS';exit_code=0
            report['next_gate']='Two independent semantic reviews of exact source/spec hashes, novelty/attribution review, and remote commit receipt are still required.'
    except (Blocked, OSError, ValueError, KeyError, TypeError, AttributeError, subprocess.TimeoutExpired) as exc:
        report['reason']=str(exc)
    report['finished_at_utc']=time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime())
    (out/'gate-report.json').write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k not in ('commands','source_files','axioms')},ensure_ascii=False))
    return exit_code

if __name__=='__main__':
    raise SystemExit(main())
