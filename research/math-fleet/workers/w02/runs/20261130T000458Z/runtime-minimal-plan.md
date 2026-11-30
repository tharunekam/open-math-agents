# Minimal pinned Lean setup: feasibility notes

This is a source-based installation plan, not a completed setup or proof verdict.
The parent reports that a single HEAD request to the official Lean 4.33.1 Linux release returned HTTP 200 and content length 570405234. This reviewer did not download or install anything.

## What the primary sources establish

- Pinned Mathlib `Cache/README.md` explicitly supports `lake exe cache get <module names>` and fetches only those files and their transitive imports. Its `clean!` command deletes downloaded compressed cache files, not the unpacked build tree. The default master/legacy trust chain should remain unchanged.
- The finite Hall module explicitly says it has few dependencies; its imports are finite-type and finite-set basics. Importing all of `Mathlib` is unnecessary for this helper.
- Pinned Lean `src/Lean/Environment.lean` reads `.olean.server` and `.olean.private` for module-system artifacts. It also reads `.ir.sig` and `.ir` for interpretation. These cannot safely be discarded.
- Pinned Lake CLI help supports module facets such as `lake build +Cache.Main:olean`. Pinned Lean `src/Lean/Shell.lean` documents `--run` and calls its interpreter on the file's `main`.

## Recommended attempt, conditional on measured size

1. Under the common exclusive runtime lock, download the exact official release once, verify SHA256 `890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235`, and inventory archive member sizes before extraction. A compressed size does not establish extracted size or sufficient space.
2. Prefer a complete compiler installation if it fits. If it does not, an interpreter-only candidate installation can omit native static archives and editor/source files while retaining the unmodified executables, all required shared libraries, and all `.olean*` and `.ir*` artifacts. Preserve sysroot-relative paths. Do not change compiler options, source files, or the checker. Avoid relying on native linking after omitting static libraries/headers.
3. Use the pinned Mathlib repository and its exact dependency manifest. In its root, an inferred, untested way to run the official cache source without building its native executable is:
   `lake build +Cache.Main:olean`
   followed by
   `lake env lean --run Cache/Main.lean get <narrow module list>`.
   This combines documented facilities, but it has not been executed here and may expose a native dependency. Such a failure is a setup problem, not a proof failure.
4. Candidate helper imports start with `Mathlib.Combinatorics.Hall.Finite` and `Mathlib.Data.Finset.Sum`, plus the exact finite-cardinality modules the elaborator requires. Arithmetic needs `Mathlib.Data.Real.Basic`, `Mathlib.Tactic.Linarith`, and `Mathlib.Tactic.Ring`. The final sufficient import list must be established by actual compilation. Avoid `import Mathlib.Tactic` and `import Mathlib` merely for convenience.
5. After extraction, use the unchanged cache command `clean!` if needed to remove redundant compressed downloads. Preserve compiled cache artifacts and their hashes/traces. Never prune `.ir*` or `.olean*` companions.
6. Validate compiler version/commit, dependency HEADs, and the exact helper source, root-qualified statement guard, and allowed-axiom report. Keep the original full-import drafts unchanged for provenance; a narrowed-import proof is a new artifact hash requiring independent review.

At the initial audit, available space was approximately 4.56 GB. The parent subsequently reports the SHA256-verified archive has uncompressed size 3,037,354,159 bytes and has started a full extraction under the common exclusive runtime lock. This reviewer has not run the compiler. An original unchanged `import Mathlib` draft cannot be compiled with merely a small dependency cache. A narrowed helper check is not the current official exact-target checker and does not establish H2.

The source-derived Hall root list is `Mathlib.Combinatorics.Hall.Finite`, `Mathlib.Data.Fintype.Prod`, and `Mathlib.Data.Fintype.Sum`. Prod imports Finset.Prod and Fintype.EquivFin; Sum imports Finset.Sum and Fintype.EquivFin; EquivFin imports Fintype.Card and provides `bijective_iff_injective_and_card`. Core `Lean.Elab.Tactic.Omega` can be named explicitly if elaboration needs it. This list covers the cited data declarations but is not yet compilation evidence.

## Source pins

- Mathlib cache README: [pinned source](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Cache/README.md), blob `d027fb238a44c1a5ff9b530d0e8a99e522e11b81`.
- Mathlib cache main: [pinned source](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Cache/Main.lean), blob `8a721d6c500554786d459d7da3319a499f3a5b3d`.
- Mathlib lakefile: [pinned source](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/lakefile.lean), blob `2afc2a7a30308ade4ea00e21966faa37232dd4dc`.
- Lean artifact importing: [pinned source](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/Lean/Environment.lean), blob `33928512dadcfa2e42a307499e9228596da0341a`.
- Lean shell/interpreter: [pinned source](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/Lean/Shell.lean), blob `3f73f6fe35d11cbccd9b6effe1bafad030fdbdce`.
- Lake build facets: [pinned source](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/lake/Lake/CLI/Help.lean), blob `0771b93d8ef6684289739644590faee450775272`.
- Hall finite module: [pinned source](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/Hall/Finite.lean), blob `6b8db6870fd34b073d43c8a34a15bf23e43aa708`.
