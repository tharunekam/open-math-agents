# Pinned API and exact-source audit

The only new external API connection is the coefficient base change from the integer cyclotomic polynomial to the rational cyclotomic polynomial. The integration reuses the existing normalized average and even-numerator theorem without changing their definitions or proofs.

| Used declaration | Exact dependency | Role |
| --- | --- | --- |
| `Polynomial.map_cyclotomic_int (d : ℕ) (R : Type*) [Ring R]` | [Mathlib `Cyclotomic/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Polynomial/Cyclotomic/Basic.lean), Git blob `91c2afa5a82764ad1b7248a308bde7409a7058f1` | `map (Int.castRingHom R) (cyclotomic d ℤ) = cyclotomic d R` |
| `Polynomial.coeff_map (n : ℕ)` | [Mathlib `Eval/Coeff.lean`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Polynomial/Eval/Coeff.lean), Git blob `93083ce9d221a682af8d0d006bbeaf611eaa5638` | `coeff (p.map f) n = f (coeff p n)` |
| `Int.cast_add` | Pinned `Mathlib` import | Rewrites the cast of the sum of two integer coefficients. |
| `OMA.Research.A086811.weightedAverage_is_int_of_even_numerator` | [Exact public normalization source](https://github.com/tharunekam/open-math-agents/blob/2583a5cb595a4aa72bcc63b60e528b33b7771fe8/research/math-fleet/workers/w07/verification/WeightedNormalization.lean), Git blob `1b027e6c4c3b5e5211b68415592bf1b8413f1df2` | Supplies `∃ z : ℤ, weightedAverage M c = (z : ℚ)` from `2 ∣ weightedNumerator M c`. |
| `OMA.Research.A086811.NumeratorParity.two_dvd_cyclotomic_numerator` | [Exact checked numerator source](https://github.com/tharunekam/open-math-agents/blob/76832232e27253ea54cd995d2ff755c3cce954f0/research/math-fleet/workers/w10/runs/20261130T040152Z/helper-checks/a086811/batch3/NumeratorParity.lean), Git blob `db94eb82fecd4efbc9f8f89ce383ff6318775cff` | Gives the even numerator from the numerical hypotheses. |

After rewriting by the two polynomial map lemmas, the remaining coefficient-cast identity is definitional: application of `Int.castRingHom ℚ` to an integer is its rational cast. The source closes this explicitly using `<;> rfl`, so it does not rely on a rewrite tactic closing the application/coercion equality on its own.

The final theorem uses only the already checked numerator theorem and the exact normalization theorem. The rational equality is literal; it contains neither integer division of rational values nor an auxiliary integrality assumption. Its strict degree bounds remain `n < 2*ell` and `n < q`.
