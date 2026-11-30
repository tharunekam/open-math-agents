# Actual verification of A108069 H1

The unchanged pinned checker accepted the exact proof in [run 46360681450](https://github.com/tharunekam/open-math-agents/actions/runs/46360681450), at source commit `ef8ef25ef2cc9c58cbc0286302e8ed0820265368` on the w01 research branch.

- Exact proof SHA256: `b355b5905abe4b964c77ad3869023e70fffa835ec2c1bbe5fba10bd7ded9a615`.
- Artifact: `15350700092`, 10,643 bytes; original archive SHA256 `1e6d100b8053cd3bbee7dd1e30a2510ddc6d8b08d20c1a00a465f1e3c612d129`.
- Original binary archive Git blob: `426dfe7dfa036ec38c57acfd54c0eb08e3fb3e09`.
- Actual checker, import-build, and proof invocation exits: zero.
- Actual complete theorem axiom report: `[propext, Classical.choice, Quot.sound]`.
- Exact compiled-source SHA256: `77222f1e2700fc33581f13d11166504fb179cd31f3c6bbbc448b06cda4d163b4`.

The independent artifact review passed 147 checks binding the run, pushed source, published adapter, fixed checker, Lean 4.33.1, all nine dependency revisions, root-qualified target guard, compiled bytes, actual exits and axiom report. All 21 internal checksum entries were verified. Every extracted evidence file is preserved byte-for-byte in `hosted/evidence/`; `hosted/artifact.zip` is the original binary archive. Only the external review's display label was normalized for publication.

This is the actual prepublication check of the research source commit. A clean one-proof PR has not yet been created for this target at this checkpoint, so no later PR-head acceptance or repository merge is asserted. The proof establishes `a(720) = 4`, hence the existing H1 attainment step. The universal upper bound H2 and parent maximum conjecture remain open.
