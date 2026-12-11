# Section 4 kernel verification

The source commit in kernel.json formalizes the fixed-interior square mean of the published geometric derivative note, its strict positivity and resulting pointwise obstruction. The fourth declaration classifies its particular pole-subtracted germ on the entire real line. The manuscript, paper/interior-verification.md, all sixteen project modules and dependency locks belong to that source commit.

The kernel replay built every project module from source with nine pinned dependency checkouts and precompiled external libraries. The four propositions and four independent type wrappers used only propext, Classical.choice and Quot.sound. The raw build, audit input and Lean output are included, with the original timings and hashes in kernel.json. The gate scripts are paired so that the source of the axiom queries regenerated during readback is byte-identical. The gate reports mechanical status only.

For a fresh reproduction check out the exact source commit in a disposable clone, locally exclude formal/.lake/ through .git/info/exclude, install the locked toolchain and dependencies, and supply this directory’s claim-manifest.json to lean_release_gate.py with output outside the source clone. The project’s own .lake/build directory must be absent before the command starts.
