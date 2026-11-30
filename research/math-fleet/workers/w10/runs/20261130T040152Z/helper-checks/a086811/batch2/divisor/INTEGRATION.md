# Connecting the actual divisor partition to the existing helpers

This guide does not alter the frozen coefficient or parity-helper sources.
The snippets are integration sketches outside the candidate's compiler batch.
Their verification status must not be inferred from the separate guarded
declarations.

## Direct use of the original finite-sum helper

With `DP` standing for `OMA.Research.A086811.DivisorPairing`, instantiate

```lean
s    := M.divisors
rest := DP.evenWeightDivisors M
reps := DP.oddWeightRepresentatives M ell
tau  := fun d => d * ell
w    := DP.quotientWeight M
```

The exact six previously abstract inputs are now obtained by

```lean
obtain ⟨hcover, hrest_disjoint, hinj, hpair_disjoint, heven, hweights⟩ :=
  _root_.OMA.Research.A086811.DivisorPairing.divisor_pairing_data
    hM hell hellOdd hellM hsquare
```

They match the existing helper's argument order:

```lean
exact _root_.OMA.Research.A086811.two_dvd_weighted_sum_of_pairing
  M.divisors
  (_root_.OMA.Research.A086811.DivisorPairing.evenWeightDivisors M)
  (_root_.OMA.Research.A086811.DivisorPairing.oddWeightRepresentatives M ell)
  (fun d => d * ell)
  (_root_.OMA.Research.A086811.DivisorPairing.quotientWeight M)
  c hcover hrest_disjoint hinj hpair_disjoint heven hweights hcoeffs
```

The remaining `hcoeffs` input is a statement about the chosen coefficient
function, as it should be. The new arithmetic theorem assumes no facts about
that function.

## Supplying the cyclotomic coefficient input

Choose

\[
c(d)=[X^n]\Phi_d+[X^n]\Phi_{dq}\quad\text{in }\mathbb Z.
\]

For `d` in the constructed representative set:

1. If `4|M`, `representative_cyclotomic_index` yields `1<d` and `4|d`.
2. `mem_oddWeightRepresentatives` yields `ell` not dividing `d`.
3. `mul_mem_divisors_of_mem_representatives` yields `d*ell | M`.
4. If `q` does not divide `M`, then it does not divide `d*ell`: divisibility
   by `q` would compose with step 3 to contradict that hypothesis.

Together with primality of `ell,q`, `n<2*ell`, and `n<q`, these are precisely
the assumptions of the earlier theorem

```lean
OMA.Research.A086811.Truncated.cyclotomic_pair_coeff_eq
```

It produces `c d = c (d*ell)`. Rewriting the difference by this equality
reduces `2 | c (d*ell) - c d` to `2 | 0`.

Thus the three complementary modules now describe a concrete route to the
following conditional numerator statement, once they pass real compilation:

> If `M>0`, `4|M`, `ell` is an odd prime occurring exactly once in `M`,
> `q` is prime and does not divide `M`, `n<2*ell`, and `n<q`, then
> `sum_(d|M) (M/d)*([X^n]Phi_d+[X^n]Phi_(dq))` is an even integer.

This conditional statement concerns a general positive `M`. It does not
silently assume that the required conditions have already been proved for
the exact A086811 definition `M=n*primorial n`.

## Remaining specialization to the reviewed even-index argument

For even `n>=4`, the separate main proof must establish:

| General-helper hypothesis | Intended exact-target justification |
| --- | --- |
| `0 < M` | `M=n*primorial n` and both factors are positive. |
| `4 | M` | Even `n` and the factor two in the primorial. |
| An odd prime `ell` with `n < 2*ell` and `ell <= n` | Bertrand's postulate, with `n>=4`. |
| `ell | M` | `ell` occurs in the primorial. |
| `ell^2` does not divide `M` | The primorial is squarefree and `ell` does not divide the even `n`, because `2*ell>n`. |
| `q` does not divide `M` | Every prime divisor of `n` and its primorial is at most `n`, while `q>n`. |

The rational definition then needs the independent normalization
`2*b(n,q) = T` after casting the integer numerator `T` to the rationals.
The index-two endpoint and the sign assertion remain separate.
