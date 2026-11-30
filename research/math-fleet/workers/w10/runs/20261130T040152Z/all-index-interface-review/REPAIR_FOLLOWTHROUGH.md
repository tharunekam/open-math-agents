# All-index integrality: source, guard, and compiler-repair review

## Scope and disposition

The original standalone assembly is retained as provenance for an exact source review. It contains the 22-module source set at `e58d580d4b9968762a997f25470607a1a381349c` and the five candidate modules at `fa72b48cb0952efd84735743f7e7c5915cbb94bc`, with every non-import body byte preserved. It is a **known-failing historical candidate**, not a new verifier request. No dispatchable request was created or queued, and no repaired standalone assembly was made.

The independent review reconstructed all 148,975 assembled bytes, checked the scope-preserving section wrappers, and inspected the three prototype guards. The archived source hash is `324a23a594dfd703782353bef3af506cb4fe0724ee071fe5a03654c79a74e375`. The original `INPUTS.json` retains all 27 immutable source identities. The large assembled source and component copies remain provenance material outside this compact publication inventory.

The owner's repaired modular run subsequently passed with the existing literal guards and complete required axiom reports. That actual run supplies the requested final-statement assurance, so no additional selected helper run is needed. The successful 198-target result belongs to the owner modular run, not to this unexecuted prototype. The independently frozen assembly review predates the final verdict and is preserved unchanged.

## Final-statement guard coverage

The exact owner guard file at [commit 154cc07](https://github.com/tharunekam/open-math-agents/blob/154cc07acfd97da6c42f3e215ccd9e7ce88f49b7/research/math-fleet/workers/w07/verification/AllIndexGuards.lean) is preserved in `owner_reference/AllIndexGuards.lean`. Its SHA256 is `62327b8ce0c4dd08072d083d8690d81ad34a88db7d10ef3e5f24cf6fe375dcd0` and Git blob is `1573519c550126d1ce8c574afcac065bbc8be658`.

It independently states the normalized coefficient-prefix interface, the literal integer cyclotomic-pair identity, and the fully quantified rational formula

\[
\forall n,q\in\mathbb N,\quad
2\le n\to q\text{ prime}\to n<q\to
\exists z\in\mathbb Z,\quad
(n\,\operatorname{primorial}(n))
\sum_{d\mid n\operatorname{primorial}(n)}
\frac{[X^n]\Phi_d+[X^n]\Phi_{dq}}{2d}=z.
\]

The coefficients and sum are over the rationals. The guard bodies refer to root-qualified source declarations. The literal formula agrees definitionally with the catalogue's integrality conjunct after expanding `M`; it adds no coefficient identity, parity, or integrality premise. The catalogue's unfinished theorem is not imported.

The owner guard file has no separate literal guard for the intermediate `n >= 5` theorem. Its exact source type was inspected and is a native target, and the all-index literal conclusion covers that range. The supplementary named prototype guards are retained for statement provenance only. They are not a kernel result or a pending request.

General nonnegativity and catalogue acceptance are separate obligations. The 154- and 198-name inventories contain support declarations; this review does not add them to earlier overlapping helper counts.

## First native failure and the owner-authored repair

Run [46360494839](https://github.com/tharunekam/open-math-agents/actions/runs/46360494839), at `87fcf235792f97eece913ccd8410bf84ad600317`, uses the original candidate bodies. `SeriesPrefix` compiled, then `NormalizedCyclotomicUnits` left three concrete goals.

| Failure | Diagnosis | Owner repair at `f38b0607bfc5c0a95542b3a2054762cd7514f667` |
| --- | --- | --- |
| Coefficient equality retained the test `1 = n`, while the hypothesis was `n ≠ 1`. | The simplifier needed the reversed disequality. | Add `Ne.symm hn1`. |
| The normalized index-one product retained an `if True` expression before `ring`. | The restricted simplification did not eliminate the conditional. | Rewrite `normalizedCyclotomic 1 = 1 - X` explicitly by `rfl`, then rewrite `cyclotomic_one`. |
| A genuinely coerced polynomial product did not match the proposed product-coercion lemma. | Without an inner polynomial ascription, the expected power-series type could elaborate the product in the target type. | State the left product as `(((∏ i ∈ s, f i) : ℤ[X]) : PowerSeries ℤ)`. |

The third edit makes the auxiliary lemma express its intended polynomial-product coercion law. The final integrality theorem types are unchanged. These are owner-authored changes; this review did not edit or repair any owner source.

The repaired module is 5,473 bytes, Git blob `15fc042c6e77e9bad13c30f4832e9873891772a7`, SHA256 `78487db8b35368f13741a344ec5fe6fdcbef32723c6dd8ef767643f53ad8e347`. Its three exact edits were independently compared with the original. The subsequent native run compiled this module, providing actual confirmation beyond the source-level diagnosis.

## Second native failure and notation repair

Run [46361403146](https://github.com/tharunekam/open-math-agents/actions/runs/46361403146), at the repaired `f38b0607` source, compiled `SeriesPrefix` and `NormalizedCyclotomicUnits` before failing in `SeriesEulerFactor`. That file used `ℤ[X]` without opening the polynomial namespace, and the diagnostic contained unresolved `X`/index-validity goals. Later unknown identifiers were downstream of those failed declarations.

The owner then published [commit 154cc07](https://github.com/tharunekam/open-math-agents/commit/154cc07acfd97da6c42f3e215ccd9e7ce88f49b7), replacing exactly eight occurrences of `ℤ[X]` with `Polynomial ℤ`. The repaired `SeriesEulerFactor.lean` is 6,125 bytes, Git blob `25d94fe76657762123402904f4270401db79ae7a`, SHA256 `e6f7fa28fdeb60643dc3dd3fcdb052c4554c56c285d01ce0f3ecdde70ebdfd4d`. Whole-file comparison confirms no other change to that module.

A narrow independent inspection of the remaining uncompiled modules found:

- `CyclotomicPartitionBridge` explicitly opens `Polynomial` and `BigOperators` before use.
- `AllIndexIntegrality` uses no polynomial shorthand, unqualified `X`, or big-operator notation needing an additional open declaration.
- The owner literal guard writes `Polynomial ℤ` explicitly where needed.

No recurrence of this specific scope defect was found. This inspection is not a substitute for compiling those remaining proofs.

The prototype's enclosing section around every original module is material: it prevents an earlier `open Polynomial` from leaking into a later component and concealing the native module-scope error.

## Evidence and boundaries

The repaired [native run 46362039687](https://github.com/tharunekam/open-math-agents/actions/runs/46362039687), job `141659157006`, succeeded at source commit `154cc07acfd97da6c42f3e215ccd9e7ce88f49b7`. All 28 modules and the generated axiom audit compiled: 29 checks, all exit zero. The complete inventory contains 198 unique actual axiom reports, exactly matching the expected targets and report JSON. The final literal all-index guard compiled. The three declarations originally selected for the prototype each have only `Classical.choice`, `Quot.sound`, and `propext` in their actual raw reports.

The evidence reviewer checked the source bindings and complete raw-report inventory. The review coordinator separately consumed the exact artifact archive: artifact `15351011595`, 16,602 bytes, SHA256 `96c187bdee6e07a2f4124d62f91e10947045cb02be9b8b49ef8aaddf68536276`. Both checks bind manifest `861098bcd0aae5490fafa42b93953b57bebb37c2cd7205c2ff280773c38b7635`. This followthrough also read the frozen verification report and the three selected raw axiom reports and verified their file identities. No prototype or selected-helper execution is added to these counts.

`REVIEW_PROVENANCE.json` binds the immutable inputs, both saved diagnostic excerpts, owner repairs, owner guard, and prototype identities. `ASSEMBLY_STATEMENT_REVIEW.md` is the independently frozen assembly/type review. All exact owner source and evidence files were read only.

This compact packet records source and statement review, actual compiler repair followthrough, and the owner's successful native result. It makes no full nonnegativity, novelty, or catalogue-acceptance claim. The known-failing prototype remains expressly excluded from any new verifier request.
