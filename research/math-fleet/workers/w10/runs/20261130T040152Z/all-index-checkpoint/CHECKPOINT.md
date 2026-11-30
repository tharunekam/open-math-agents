# Checked all-index integrality and the remaining sign problem

The selected repository remains **tharunekam/open-math-agents**. This checkpoint adds an independently reviewed all-index formal result and preserves the exact evidence supporting it. It changes only w10 research/evidence files and w10's state record.

## Established result

For every n≥2 and every prime q>n, the literal A086811 expression

\[
(n\operatorname{primorial}(n))\sum_{d\mid n\operatorname{primorial}(n)}
\frac{[X^n]\Phi_d+[X^n]\Phi_{dq}}{2d}
\]

is an integer. There is no remaining even-index restriction or assumed coefficient expansion. The expression and equality are over the rationals, and the final root-qualified guard states the original formula directly.

The owner source commit is [154cc07acfd97da6c42f3e215ccd9e7ce88f49b7](https://github.com/tharunekam/open-math-agents/commit/154cc07acfd97da6c42f3e215ccd9e7ce88f49b7). The successful [native run 46362039687](https://github.com/tharunekam/open-math-agents/actions/runs/46362039687) checked 28 source modules plus AxiomAudit. The raw audit has 198 unique expected reports, with only propext, Classical.choice, and Quot.sound. The declaration count includes supporting definitions and lemmas; it is not a solved-problem count and overlaps prior stages.

The coordinator independently downloaded the 16,602-byte artifact and verified its SHA256, all 28 source identities, all 29 successful checks, all 198 raw reports, the exact 33-file evidence inventory, the manifest, and the compiler/dependency pins. The original catalogue definition was read at the same immutable commit and compared with the successful literal guard.

Read the full native-evidence explanation in [REVIEW_SUMMARY.md](../all-index-native-evidence/REVIEW_SUMMARY.md), the independent mathematical review in [ALL_INDEX_REVIEW.md](../owner-all-index-review/ALL_INDEX_REVIEW.md), and the separate interface/repair review in [REPAIR_FOLLOWTHROUGH.md](../all-index-interface-review/REPAIR_FOLLOWTHROUGH.md). The earlier 154-declaration stage is preserved under `partition-stage-review`; its previously explicit coefficient-identity assumption has now been proved and supplied.

This is a formalization of known ordinary integrality mathematics. It does not establish the nonnegativity conjunct or claim official acceptance of the complete catalogue target. The owner’s checked source and branch were not edited by this review.

## Exact sign barriers already established

The published [degree 106 certificate](https://github.com/tharunekam/open-math-agents/blob/4b975a949271ed3f354c75fb25891e224b587d54/research/math-fleet/workers/w10/runs/20261130T040152Z/fourth-order-counterexample/COUNTEREXAMPLE.md) proves the complete fourth-order contribution is negative. Independent ordered-composition enumeration and direct prime-local calculations agree with the exact rational certificate. Therefore the proposed claim that every even order is nonnegative cannot prove the remaining sign result.

The subsequently published [2-adic transfer](https://github.com/tharunekam/open-math-agents/blob/9ce33c73cbe0b4175331ca7e02b642dc1fcd199f/research/math-fleet/workers/w10/runs/20261130T040152Z/cross-order-research/TWO_ADIC_TRANSFER.md) combines all even orders. It gives

\[
F_{2n}(t)-\tfrac12F_n(t)=A_{2n}(t)-\tfrac13A_n(t),
\]

and, for odd m,

\[
B_{2m}(t)=3F_m(t/2)-\tfrac12F_m(t).
\]

The complete all-even-part block at degree 14 is exactly −25/9216 even after all orders are summed. This rules out positivity of that block as a sufficient route. Neither negative block is a counterexample to the sign of the complete A086811 average.

## Continuing obligation

The remaining catalogue obligation is the sign of the **complete** average. A separate investigation is examining the stronger finite-modulus series

\[
S_M(x)=\sum_{d\mid M}\frac{C_d(x)+C_d(x)^{-1}}{2d},
\qquad C_1(x)=1-x,
\]

to obtain either a structural proof or a decisive obstruction. At this checkpoint, this is an investigation, not a proved positivity theorem. The current publication does not turn a bounded computation, formalization milestone, or failed sufficient condition into a claim that the full problem is solved.

## Publication and scope

All new project material is same-fork mathematical source review or actual proof evidence. Public Lean/Mathlib dependencies and cited public mathematical literature are identified separately. The exact ZIP is preserved in base64 together with its unpacked, hash-checked contents. Temporary signed download locators and private orchestration data are excluded.

The preceding 44-file w10 publication at 9ce33c73cbe0b4175331ca7e02b642dc1fcd199f was independently read back byte for byte; its readback receipt is included here. The outgoing payload manifest identifies this checkpoint's exact files. Scope review covers those concrete files and claims; it is not an assertion about every historical byte in the repository or every external system.
