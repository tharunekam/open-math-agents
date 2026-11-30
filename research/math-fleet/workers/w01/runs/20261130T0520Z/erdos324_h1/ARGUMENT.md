# Erdős 324: exact H1 argument

The candidate proves only `OMA.R_Erdos324_erdos_324_R1.H1` from the reduction
at main commit `bd52a2fbaba43da1b990159816cfa1637ca36f15`. The immutable reduction
blob is `aac08aa754dd07471d0c2d1df5c4bb150d768f55`; its exact bytes are preserved
in `sources/reductions/Erdos324.erdos_324.R1.lean`.

The antecedent supplies a natural degree parameter `d`, integer coefficients
`c : Fin d → ℤ`, and injectivity of the coefficient-sum expressions whenever
the first coordinates of the two pairs satisfy `a₁ ≤ a₂`.

Construct the integer polynomial

`f = ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i.1 + 1)`.

Evaluation distributes over this finite sum, and each summand evaluates to
`c i * (n : ℤ) ^ (i.1 + 1)`. This uses the ordinary Mathlib evaluation lemmas
`Polynomial.eval_finsetSum`, `Polynomial.eval_C_mul`, and
`Polynomial.eval_X_pow`. No coefficient existence is constructed or assumed
beyond H1's exact antecedent.

For any two natural pairs `(a₁, b₁)` and `(a₂, b₂)` in the prescribed set, their
membership hypotheses give `a₁ < b₁` and `a₂ < b₂`. Rewriting equality of the
polynomial sums gives the exact equality expected by the coefficient hypothesis.
Totality of the natural-number order gives two cases. In the first, apply the
hypothesis in the given order. In the second, exchange the entire pairs, use
the symmetric sum equality, and reverse both resulting coordinate equalities.
Product extensionality then proves `Set.InjOn`.

There is no restriction on `d`, including zero, and no bound on the natural
inputs. The proof does not use the imported declaration `Erdos324.erdos_324`,
the reduction's `main` theorem, or H2. H2 remains the separate coefficient
existence obligation; this candidate does not solve Erdős Problem 324.

## Validation boundary

The unchanged standard repository linter is run against the actual candidate
bytes. The argument above is a mathematical/source review, not a Lean kernel
acceptance claim. A hosted build against the frozen Lean/Mathlib environment,
the exact target guard, and the allowed-axiom audit are still required.
