# Six certificate and compression helpers verified

The worker now has 60 distinct kernel-checked helper theorems, each with a separately restated statement guard. The previous accepted checkpoint contained 54 pairs; this request adds exactly six pairs. This count is a union of verified declarations, not a count of compiler report lines, and it does not mean that the parent Erdos1013 R2.H2 problem is solved.

## Actual successful verification

The canonical helper workflow run is `46396603621`, job `141785957821`, on request-only commit `b331d06a4b7cc969bba5c16ebff681c9ff5dde1d`. Its immutable source and guard commit is `1f1fcbb92aaa7fb81b62db5b44b1a3f75686a76b`. The actual artifact is `15370375024`: 61,601 bytes, SHA256 `2b26cc7ccf7241106cae31be4bfaaee4bcfcf76afee5291d8a79a75798de1bd9`.

The root and an independent reviewer checked the downloaded artifact bytes against GitHub's digest, all 16 manifest entries and all 17 raw files, the exact immutable request/source/guard/audit/assembly identities, and the semantic verification key. The compiler exited successfully without timeout. All 12 selected source and guard reports occurred exactly as expected and used only `propext`, `Classical.choice`, and `Quot.sound`. The reports also matched the saved `axioms.json` and `result.json`. The actual job log records 28 passing verifier tests.

The mathematical runtime remains pinned to Lean `v4.33.1`, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, and formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. All nine package revisions, Lake, and the formal-conjectures manifest were checked. Before/after environment files are identical within the run. The recorded, unpinned elan manager changed from 4.4.0 to 4.5.0 between earlier runs and this one; the installer script digest and every pinned compiler/package field stayed exact. The reviews record this difference explicitly.

## Statements added

| Theorems | Content |
|---|---|
| `card_le_cover_of_exclusive_requirements`, `card_le_tau_of_exclusive_requirements` | Distinct actual coloring/apex requirements whose possible independent containers are exclusive force a matching lower bound on cover cardinality. The minimum version uses an explicitly supplied attained cover family. |
| `weight_sum_le_cover_mul_capacity`, `weight_sum_le_tau_mul_capacity` | Nonnegative integer weights on actual requirements, and an explicit capacity bound for every possible independent container, give total weight at most cover size times capacity. Zero weights and zero capacity are allowed. The minimum version again supplies attainment. |
| `injective_of_adj_or_three_edges`, `card_le_triangle_free_target_of_adj_or_three_edges` | If every distinct vertex pair is adjacent or joined by a three-edge walk, every adjacency-preserving map into a triangle-free simple graph is injective. A finite-cardinality consequence follows. |

The first four statements give general mathematical justification for exact lower-bound certificate methods. Their finite JSON instances remain ordinary exact computational proofs until separately formalized. The last two statements give the general homomorphism obstruction underlying the literal path certificates for the three 42-vertex graphs.

## Rejected partial-clone request and repair

Run `46396129722` on commit `66c17400667428c4269fb8fb8cb08c2da2ad1756` is rejected and contributes zero accepted pairs. Its artifact has 66,572 bytes and SHA256 `d3cc9ebd2c63b89e29a1fa19717ebaac0e80954afbd406d968dac4308849fb75`. Both audits preserve all 16 raw files and verify all 15 manifest entries. Its only remaining compiler error is a cast-normalization mismatch in the chromatic-number-four equivalence. The other diagnostic sites from earlier requests are repaired, but a failed whole request is not partially accepted.

`ColorCoverThreeCastRepair.lean` changes exactly that proof site: it specializes the Mathlib equivalence to the actual graph and natural palette index 3, normalizes `Nat.cast_ofNat` into a typed local equivalence, and rewrites with that equivalence. All 62 theorem statements, the accepted 54-theorem prefix, imports, and the full guard file remain unchanged. Its SHA256 is `3de63937e828afcb8e450c347baa4b4ab715ac0637d2dbb1578506dbaa66fb44`. Actual hosted compilation is still required.

## Scope and continuation

These are helper proofs. `official_checked`, `catalog_acceptance`, and `R2_H2_solved` remain false. The exact finite cover cases, local compression exclusions, and construction-specific ratio barriers do not establish a global minimum graph order or the eventual adjacent-minimum ratio asserted by R2.H2. The remaining work is to complete the frozen partial-clone and class/barrier requests and continue the independently checked finite construction search.
