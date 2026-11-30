# Independent review: affine parameter order arithmetic

**Verdict: PASS for ordinary mathematics and source review only, with no correction requested.** The frozen source is `resume2-container-order/AffineOrderArithmetic.lean`, SHA256 `b24b96ed83a9bf709cd8c8930a3506093910401f2b3c61d1912a912a4b1e38b1`, 2,698 bytes. I read all six theorem statements and proof bodies. No Lean compiler, kernel check, or actual axiom report was run; no source was modified.

The conclusion is

\[
(p^d)^{d+1}\le4^{p^d-1}
\qquad(p\ge2,\ d\in\mathbb N).
\]

The hypotheses and zero-dimensional case are correct. The result bounds the full affine parameter space, so it does not require an order theorem for soluble linear groups. Applying it to actual affine or permutation groups is outside this narrow review.

## Six proofs

1. **`succ_le_two_pow`.** The base is `1 ≤ 1`. At the induction step, `n+2 ≤ 2(n+1)` uses only natural nonnegativity; multiplying the induction hypothesis by two and expanding `pow_succ` gives the required bound. The multiplication direction is correct.
2. **`le_two_pow_pred`.** Applying the first theorem to `p-1` gives `p-1+1 ≤ 2^(p-1)`. The explicit hypothesis `1 ≤ p` makes `p-1+1=p`; rewriting proves the claim. No invalid cancellation of truncated natural subtraction is used.
3. **`geometric_identity`.** With `S = ∑_{j<d} p^j`, the induction step expands the finite sum and `p^(d+1)`. Ring identities rewrite `(p-1)(S+p^d)+1` to `((p-1)S+1)+(p-1)p^d`; the induction hypothesis replaces the first part by `p^d`. The expression becomes `p^d(p-1+1)`, which equals `p^d p` under `p ≥ 1`. This is an exact geometric-sum identity over naturals, including `p=1` and `d=0`. Treating `p-1` as a ring-normalization atom is valid; its relation to `p` is used only through the explicitly proved equality.
4. **`quadratic_le_two_geometric`.** The induction hypothesis bounds `d(d+1)` by twice the old sum. The first theorem and base monotonicity give `d+1 ≤ 2^d ≤ p^d`. Twice that inequality supplies exactly the increment `2(d+1)` needed to pass from `d(d+1)` to `(d+1)(d+2)`. After the finite-sum successor rewrite, the `nlinarith` target is this polynomial addition of inequalities. There is no omitted positivity hypothesis.
5. **`affine_exponent_le`.** Multiplying the previous inequality by the natural `p-1` gives `(p-1)d(d+1) ≤ 2(p-1)S`. The geometric identity then yields `(p-1)d(d+1)+2 ≤ 2p^d`. The same identity proves `1 ≤ p^d`; the final `omega` step therefore handles `p^d-1` with valid natural subtraction. This explicit positivity argument avoids relying on an unconfirmed `Nat.one_le_pow` call signature.
6. **`affine_parameter_bound`.** Both nested powers are converted with `pow_mul`. The base bound `p ≤ 2^(p-1)` gives `p^(d(d+1)) ≤ 2^((p-1)d(d+1))`. The fifth theorem bounds this exponent by `2(p^d-1)`, and monotonicity for base two applies. The last equality is `2^(2k)=(2²)^k=4^k`. The `rw [pow_mul]` direction is appropriate at each displayed equality: it unfolds the side containing a product exponent to the corresponding nested power.

## Boundary and verification notes

At `d=0`, the geometric identity gives `1=1`, both exponent bounds have left and right sides zero, and the final parameter inequality is `1 ≤ 1`. At the smallest nontrivial instances `p=2,d=1` and `p=2,d=2`, the final bound is an equality. No positive-dimension premise is introduced. The theorem is stated only for `p≥2`; primeness is unnecessary for this arithmetic component.

The source uses the already imported Mathlib natural-power monotonicity, finite-sum successor, and power-multiplication interfaces. Their actual availability and tactic elaboration in the pinned runtime remain unverified here. In particular the `Nat.pow_le_pow_left/right` applications, `Finset.sum_range_succ`, `ring`, `omega`, and `nlinarith` have been inspected as source, not executed as Lean proofs. No concrete source failure was identified.

The author recorded two source-robustness changes in `ARITHMETIC_CHANGE.json`: explicit ring/rewrites for the geometric identity and positivity derived from that identity. This review binds the final frozen source and independently verifies its mathematical argument; it does not claim an independently reconstructed byte diff against the earlier draft. The old draft hash is provenance, not a second reviewed source.

This review reads only current same-project workspace material, changes no candidate or verification request, and performs no remote action. The independent verdict is limited to these six arithmetic bodies; the larger group-order composition has a separate owner and still needs its own review and compilation.
