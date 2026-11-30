# All-index A086811 integrality: independent native-evidence readback

## Verified result

The native run at source commit [`154cc07acfd97da6c42f3e215ccd9e7ce88f49b7`](https://github.com/tharunekam/open-math-agents/commit/154cc07acfd97da6c42f3e215ccd9e7ce88f49b7) successfully checked the literal integrality formula for every allowed index and prime. Put

\[
M_n=n\prod_{p\le n,\;p\text{ prime}}p.
\]

For every natural number \(n\ge2\) and every prime \(q>n\), the checked result is

\[
\exists z\in\mathbb Z,\qquad
M_n\sum_{d\mid M_n}
\frac{[X^n]\Phi_d(X)+[X^n]\Phi_{dq}(X)}{2d}=z
\quad\text{in }\mathbb Q.
\]

The final declaration is `OMA.Research.A086811.scaledCyclotomic_is_int`. The root-qualified example in [`AllIndexGuards.lean`](https://github.com/tharunekam/open-math-agents/blob/154cc07acfd97da6c42f3e215ccd9e7ce88f49b7/research/math-fleet/workers/w07/verification/AllIndexGuards.lean) writes out this rational formula, rather than assuming a coefficient expansion or referring only to an opaque proposition. Its only hypotheses are `2 ≤ n`, `q.Prime`, and `n < q`. The guard compiled in the same run as the proof.

This establishes the integrality conjunct. **General nonnegativity and the full catalogue conjunction remain unresolved by this work.** The ordinary integrality result is known mathematics: Sherry Gong's 2009 paper, [On a problem regarding coefficients of cyclotomic polynomials](https://doi.org/10.1016/j.jnt.2009.04.008), proves the scaled averages integral. This packet records a formalization and its verification, without claiming a new ordinary theorem or official catalogue acceptance.

## Actual native check and independent consumption

The coordinator independently read the successful [GitHub run](https://github.com/tharunekam/open-math-agents/actions/runs/46362039687), fetched every source at its immutable commit, downloaded the actual artifact, and ran the separate `verify_archive.py` consumer.

| Identity or check | Observed result |
|---|---|
| Repository | `tharunekam/open-math-agents` |
| Run / job | `46362039687` / `141659157006` |
| Artifact | `15351011595` |
| Downloaded ZIP | 16,602 bytes |
| ZIP SHA-256 | `96c187bdee6e07a2f4124d62f91e10947045cb02be9b8b49ef8aaddf68536276` |
| Manifest SHA-256 | `861098bcd0aae5490fafa42b93953b57bebb37c2cd7205c2ff280773c38b7635` |
| Source modules | 28, exact manifest order and source hashes |
| Compile checks | 29 exit-zero checks: 28 modules and `AxiomAudit` |
| Named declaration reports | 198 unique reports, exact expected target set |
| Artifact file set | All 33 files accounted for, UTF-8, with recorded hashes |
| Lean | 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |

The raw axiom log is parsed independently of the runner's JSON. Every name occurs exactly once; the independently reviewed target inventory, manifest, raw log, and report agree. Every reported axiom is in `{propext, Classical.choice, Quot.sound}`. The final all-index theorem, its `n ≥ 5` companion, and the actual cyclotomic-to-finite-Euler coefficient bridge each use exactly those three permitted axioms. There is no `sorryAx` or other unexpected axiom in these reports.

The consumer also verifies the generated axiom-audit source hash, the final source-validation report, and equality of the runtime identities recorded before compilation and in the proof report. `ARCHIVE_READBACK.json` contains the complete result. `RUN_METADATA.json` binds the downloaded archive to the successful run and source commit; the archived proof report itself does not contain a commit identifier. Temporary signed download addresses are excluded from the saved metadata.

The exact ZIP is preserved as `artifact.zip.base64`, in addition to the unpacked evidence. Decode it with Python's `base64.b64decode` and compare the SHA-256 above to recover the original archive after the workflow artifact's retention period. The consumer invokes no Lean process and performs no installation or network access: the native proof check is the identified GitHub run.

## Why the former assumptions are now discharged

The earlier 154-declaration checkpoint proved the finite partition expansion and parity argument, but its integration theorem explicitly required the true cyclotomic pair to equal the finite Euler pair. The new bridge proves that identity. It normalizes the exceptional index-one factor to `1 - X`, works with invertible formal power series, applies the cyclotomic divisor-product identity and multiplicative Möbius inversion, then transfers the required finite coefficient prefix back to polynomials.

For `n ≥ 5`, the bridge feeds the previously checked finite-partition parity theorem. The divisibility conditions required by that bridge follow from `d ∣ M_n` and `q > n`; they are proved inside the integration theorem. Exact small-index results cover `n = 2` and `n = 3`, and the checked even-index theorem covers `n = 4`. Thus the final theorem retains no conditional coefficient, partition, pairing, or parity hypothesis.

The frozen source's introductory comment still says compilation is pending. That comment predates this successful run. This packet gives the subsequent native verdict without modifying the owner's source or altering its identity.

## Repairs and trust boundary

The original all-index integration run failed in three local goals in `NormalizedCyclotomicUnits`. The owner repaired the reversed equality simplification, the normalized index-one unfolding, and an auxiliary product-coercion statement that needed an explicit inner polynomial type. The latter is a genuine correction to that auxiliary statement, so this packet does not claim every declaration's text remained unchanged. The final integrality statements remained unchanged.

The next run compiled that module, then found missing polynomial notation scope in `SeriesEulerFactor`. The final owner repair replaced eight instances of `ℤ[X]` with the explicit type `Polynomial ℤ`. The successful run checks the resulting actual source, including all earlier modules and the literal guards.

The runner and workflow were also compared with the earlier checked even-index versions. The workflow change only expands the diagnostic-log list. The runner adds the exact new module/import/scope inventories, recognizes the one allowlisted `MultiplicityVector` abbreviation, and changes the audit import to `AllIndexGuards`. The compiler checks, axiom policy, native runtime pins, read-only GitHub permission, and isolated candidate-build behavior remain in place. The exact runner and workflow identities were fetched again at the successful source commit.

Prebuilt public Mathlib imports were reused after the pinned dependency checks. This is not a claim of a clean rebuild or independent origin attestation for every dependency binary. The existing official parent-theorem checker was not run by this helper workflow.

## Repository scope and counting

All project source and evidence in this packet come from the selected fork. Its 28 modules import only exact same-repository local modules and public Mathlib. The separate `SOURCE_BOUNDARY_CHECK.json` records that source inventory and the absence of the forbidden proof tokens. No other project repository was read or modified to prepare this packet.

The 198 targets include definitions and supporting lemmas; they are **not 198 solved catalogue problems**. The previous 114- and 154-declaration checks are stages of this same proof bundle. Earlier w10 helper declarations also overlap the w07 bundle, so those counts must not be added as disjoint results.

The reviewed standalone prototype was never submitted for an additional verifier run. The actual modular run already compiled the required literal guards and audited the final declarations; another native run would add no necessary verification at this boundary.
