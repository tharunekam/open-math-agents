# Bounded repository provenance and leakage audit

Audit date: 2026-11-30. Permitted repository: [tharunekam/open-math-agents](https://github.com/tharunekam/open-math-agents) only.

## Result

**No credential or proprietary-data leakage indicator was found in the bounded material inspected.** The original research publication consists of the expected 11 files, and the separately inspected PRs #1–#4 each add one mathematical proof file. Every inspected publication/source payload matches its GitHub blob hash. This is a scoped finding about these bytes and diffs, not a guarantee about all repository history, ongoing workers, or future publications.

The repository metadata reports public visibility. This audit used read-only GitHub requests addressed to this exact repository and local files in the designated working directory. It did not inspect another repository, account, workspace, or service. It made no branch, PR, issue, workflow, or external-message mutation.

## A. Original 11-file publication and control release

Sources: [deliverable commit 1d8fa4250b413fb1d83fbe067ca01ff2aa9c7dd4](https://github.com/tharunekam/open-math-agents/commit/1d8fa4250b413fb1d83fbe067ca01ff2aa9c7dd4), parent `7cc1202415b18d0ff8748109025e397f7d8e7327`; [release commit 0f6b38d76a8cbd2b50df152b577fb4b9dd36514d](https://github.com/tharunekam/open-math-agents/commit/0f6b38d76a8cbd2b50df152b577fb4b9dd36514d), parent `e8a9297ce6cadef5e8b84b7802c2733838c5802a`.

The deliverable changes exactly 11 paths: ten additions and one modification, with 956 added and 6 removed lines. The first ten paths below are relative to `research/math-fleet/workers/w09/runs/20261130T032442Z/`; the final row gives its full repository path.

| Inspected file | Bytes | Git blob |
| --- | ---: | --- |
| `finite-groups-review/HANDOFF.md` | 17,569 | `4e223fe3b481fc45b4f4eb071b91dd8546a691c0` |
| `finite-groups-review/counterexample_certificate.py` | 3,540 | `cd434f67e009bdadd7651c725beed5a13f7321b5` |
| `finite-groups-review/certificate_result.json` | 2,243 | `fce48ccc81823817c07c0cb2fb4425b26f90a6ac` |
| `independent-finite-review/REVIEW.md` | 10,959 | `821a66680e24ecd7ebbbe1d13a25d93c183ac79c` |
| `independent-finite-review/REVIEW.json` | 4,477 | `c20cd902f7badbe0e2ed55a381e68c12b42835ba` |
| `independent-finite-review/certificate_rerun.json` | 2,243 | `fce48ccc81823817c07c0cb2fb4425b26f90a6ac` |
| `fleet-resume/target-reduction.lean` | 4,948 | `6794c43a04cce6cfdead924756ed42efa19fc949` |
| `CONTINUATION.md` | 5,615 | `3cce7e0d597d580dddafde9658124afd598a2056` |
| `RUN.json` | 1,041 | `e9b87936ff53ce7b42b82e27c80daabf1a1b35f7` |
| `MANIFEST.json` | 2,655 | `5163a4f4729ce0f7c5eb81c0d37aee21bd893fc5` |
| `research/math-fleet/workers/w09/STATE.json` | 7,451 | `bf778f354037cf3eeb9e377996d23159ebc4abe2` |

The 62,741 bytes in the local publication payload reproduce all 11 Git blob hashes and the exact changed-path set. The target-reduction copy also matches the [same-repository source at pinned commit 528f38f78a24a16b211dc1bb4b27fe3e1b376221](https://github.com/tharunekam/open-math-agents/blob/528f38f78a24a16b211dc1bb4b27fe3e1b376221/reductions/Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R2.H2.R1.H1.R1.lean) byte for byte.

The release commit changes only `research/math-fleet/CONTROL.json`: it appends the w09 finish event, advances revision 80 to 81, updates the timestamp, and clears that worker's lease. No other worker lease or target change appears in that diff. Its unchanged `upstream_repository` field names the public upstream project; that is inherited context, not a new dependency or evidence of an external-repository read.

The complete 11 file texts, both commit messages and author/committer metadata, and the release diff were inspected for credentials and provenance. Author/committer email domains are GitHub no-reply domains. File URLs point to this repository or the cited arXiv paper. The reviewer field in `REVIEW.json` contains a canonical subagent task identifier that resembles an absolute path; it does not identify a credential or demonstrate access to a private filesystem.

Historical PR numbers and old handoff statements in `STATE.json` are largely inherited from the parent. The added `previous_next_action` preserves the old next-action text. The new continuation explicitly distinguishes imported historical PR references from PRs in this fork. Public bibliography and inherited upstream references are not evidence of commingling with proprietary repositories.

## B. Separate snapshot audit of newer proof PRs

The PR collections were read only for #1–#4. Each base and head belongs to `tharunekam/open-math-agents`. Full proof contents were fetched at the following exact heads and their Git blob hashes recomputed.

| PR | State at read | Exact head | Sole added file | Bytes / Git blob |
| --- | --- | --- | --- | --- |
| [#1](https://github.com/tharunekam/open-math-agents/pull/1) | Merged | `cd5419783958b76e9e7ef6c8848fbd632d665549` | `proofs/oeis-a349661.R1.H1.lean` | 8,841 / `f79a4ad8e2352fda7322957c4c372ab0a4abdb90` |
| [#2](https://github.com/tharunekam/open-math-agents/pull/2) | Merged | `7348137a67535987047aae93cd755288528c3e3e` | `proofs/oeis-a108068.R1.H1.lean` | 2,003 / `c60ddfc64baff71f1bec23b2be7805d1c7f6e5a4` |
| [#3](https://github.com/tharunekam/open-math-agents/pull/3) | Open | `e9f3bbc59dfa5583115dc4f0742b482ae64ccfaf` | `proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.lean` | 290,682 / `c647435815b5361cb8e8f13eeec2dcaa2e9be904` |
| [#4](https://github.com/tharunekam/open-math-agents/pull/4) | Open | `89428d4daf4686da826cc2c812a77ae4d7d895a0` | `proofs/Erdos853.erdos_853.parts.i.R1.H1.lean` | 3,600 / `ae0c1839e930968031051be5a3ae602c46f43840` |

**None of these four PR diffs changes `check-proof`, any workflow file, checker, reduction, target statement, policy file, or any other path.** This conclusion comes from their complete one-file changed-path lists, not from their PR descriptions alone.

PRs #1, #2, and #4 contain one commit each. PR #3 contains two commits, `48f32666a56b9f7609f1d9351ed4eb038c5e70dc` and `e9f3bbc59dfa5583115dc4f0742b482ae64ccfaf`; both individual commit path lists were also checked and change only that same proof file. Thus the inspected PR #3 sequence contains no intermediate workflow change hidden by the final diff.

PR #3 uses the fixed non-main base `1802130f1dd8e2b387fb77e9475d80218d2ddf04` on `proof-validation/base-1802130f1dd8-0c881b18c478`. The “no workflow changes” finding is relative to that PR's own base; it does not assert that its inherited workflow tree is identical to current main. The other PR bases were `528f38f78a24a16b211dc1bb4b27fe3e1b376221`, `fe4f2e2e7108e01e6108e8ac194060421e27b663`, and `5423aebc6b1bd7f48c02bf689f5229deb2aee08b`, respectively.

All 305,126 proof-source bytes were scanned. No credential patterns, URLs, email addresses, filesystem paths, string literals, or explicit I/O/elaboration-execution directives were found in those source files. Their imports are existing `OMAReductions` modules and, in PR #3, Mathlib. Comments describe mathematical scope. PR titles and bodies were also screened; their links remain within this repository.

PR #3 contains large numerical bitmask and split-guidance tables. Its comment attributes the midpoint checker to blob `d19132d916ee88e240cc7943725ae4491ee4f6f7`; this exact [blob resolves through the permitted repository](https://api.github.com/repos/tharunekam/open-math-agents/git/blobs/d19132d916ee88e240cc7943725ae4491ee4f6f7), and its retrieved bytes reproduce that hash. This corroborates the cited source identity. This provenance audit did not independently regenerate every numeric table or establish mathematical correctness.

## C. Local support material and method

All 21 regular UTF-8 files present in `finite-groups-review/`, `independent-finite-review/`, and `fleet-resume/` were additionally screened, including planning snapshots and the publication payload. No secret-pattern match was found. These supporting files are not thereby approved as a publication bundle.

The Git-root inventory was confined to the designated working directory without following directory symlinks. It found only the scratch root's Git marker and no configured remotes. No outside Git configuration, repository tree, or account inventory was read.

The screening covered recognizable private-key blocks, GitHub/AWS/OpenAI-style/Google/Slack credentials, JWTs, authorization headers, credential-bearing assignments and URLs, and markers of sensitive exports. URLs, email domains, imports, metadata, comments, and changed paths received contextual review. Commit and SHA-256 digests were treated as content identifiers, not credentials.

## Limits and next-mutation controls

This is not a forensic audit of every previous tool call, all repository history, uninspected branches, hidden credentials in arbitrary encodings, or external systems. Pattern scans can miss unknown secret formats and cannot prove that every generated sentence or integer has no undisclosed source. The full inherited CONTROL file, imported Lean dependencies, CI logs/artifacts, and workflow behavior were not re-audited here. Proof acceptance and current active-worker status require the separate live proof review.

The PR findings apply only to the heads listed above; new commits require a fresh diff check. For subsequent mutations:

1. Keep every repository selector and destination allowlisted to `tharunekam/open-math-agents`; avoid global account/repository searches.
2. Build an explicit changed-file manifest from intended proof or worker-run paths. Do not publish a whole scratch directory, raw connector payload, configuration file, or coordination scratch bundle.
3. Recompute content hashes and screen the exact proposed bytes and metadata before publication; retain public source attribution and separate inherited historical claims from newly verified evidence.
4. Recheck the destination branch head and worker/target ownership immediately before the guarded update. Preserve active owners and reject an unexpected diff or destination.
5. Preserve this packet's frozen hashes. For new reviewer metadata, a plain role/task label is clearer than a path-like identifier.
