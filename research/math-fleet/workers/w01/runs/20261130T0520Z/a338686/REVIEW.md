# Independent review: A338686 finite floor-division step

## Verdict and exact artifact

**PASS: exact source, every witness, every lower bound, and every natural-number quotient.** The candidate is ready for the pinned Lean and unchanged official-checker gates. This review itself establishes no compiler verdict or transitive axiom report.

| Identity | Value |
|---|---|
| Exact obligation | `oeis-a338686.R1.H1` |
| Candidate path | `proofs/oeis-a338686.R1.H1.lean` |
| Candidate SHA256 | `499b8cd61355648de1c2c0dca6cfd56294cecdba5aa6ba1481cf7655f0d9d613` |
| Candidate Git blob | `28235733a303e2b2c1c92563b0fee613e6ce4416` |
| Candidate bytes | 8,295 |
| Source commit | `bd52a2fbaba43da1b990159816cfa1637ca36f15` |
| Reduction blob | `54a2796d66575e4f0744bc6e41a3844321eb8850` |
| Statement blob | `218856d4087550b5615b4f3b034e5e771f9966cd` |
| Detailed review SHA256 | `d4a365e1d83c60f88daf60bc31901ce7238607612a92277feadd2548ce6ededa` |

Both source files were independently fetched from the selected repository at the fixed commit and matched against their Git blob identities.

## Exact statement and floor convention

The [registered reduction](https://github.com/tharunekam/open-math-agents/blob/bd52a2fbaba43da1b990159816cfa1637ca36f15/reductions/oeis-a338686.R1.lean) defines H1 as:

```lean
∀ n : ℕ, n ≤ 200 →
  (0 < n → ∃ x y z : ℕ,
    1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = n)
```

The candidate declares exactly `theorem OMA.solution : OMA.R_oeis_a338686_R1.H1`, with the permitted import `OMAReductions.R_oeis_a338686_R1`. It preserves every quantifier and bound. `x` is nonnegative by its natural-number type; `y ≥ 1` and `z ≥ 2` are explicit parts of the required conjunction.

The [parent statement](https://github.com/tharunekam/open-math-agents/blob/bd52a2fbaba43da1b990159816cfa1637ca36f15/statements/oeis-a338686.lean) agrees with the [primary OEIS entry A338686](https://oeis.org/A338686): fifth powers and squares with these lower bounds, and the **floor** of `z²/7`. Since `z²` is a natural number, Lean's natural division implements this convention. No divisibility-by-seven hypothesis is intended. The primary entry already reports empirical verification through two billion; this finite formal certificate does not claim a new numerical verification range or resolution of the parent conjecture.

## Actual-source extraction and independent calculation

The reviewer wrote `review_a338686.py` independently and did not run or import the author's generator. The script reads the actual candidate bytes, verifies their SHA256 and Git blob, removes nested comments, and matches the **entire executable source** against the reviewed skeleton. Extra declarations, changed imports or types, hidden tactics, and trailing code would fail this match.

It extracted exactly 200 ordered tuple branches for `n = 1, ..., 200`. For every source-extracted triple `(x,y,z)`, it independently checked:

1. All three coordinates are natural numbers.
2. `y ≥ 1` and `z ≥ 2`.
3. Euclidean division `z² = 7q + r` with `0 ≤ r < 7`.
4. The exact rational inequalities `q ≤ z²/7 < q+1`, using `Fraction` without floating point.
5. The required integer equality `x⁵ + y² + q = n`.

The auxiliary witness JSON was compared only after these source-based calculations. Every tuple and recorded quotient/remainder matched the independent result.

All checks passed:

- **200/200** branches and equations.
- **600/600** natural coordinates.
- **400/400** explicit lower-bound checks.
- **200/200** Euclidean quotient/remainder identities and exact floor inequalities.
- Exactly the full positive range, including both endpoints.

The maximum supplied coordinates are `(2,14,37)`. The remainder counts are:

| Remainder of `z²` modulo 7 | Number of branches |
|---:|---:|
| 0 | 30 |
| 1 | 55 |
| 2 | 61 |
| 4 | 54 |

Thus **170 cases use a nonzero remainder**. Their floor terms are intentional; replacing the natural division with an exact rational equality would change the problem and invalidate those witnesses.

## Endpoints and case coverage

At `n = 1`, the candidate uses `(x,y,z) = (0,1,2)`:

\[
0^5+1^2+\lfloor4/7\rfloor=0+1+0=1.
\]

Both lower bounds are attained. The quotient is zero and the remainder is four, explicitly testing the floor convention.

At `n = 200`, it uses `(0,5,35)`:

\[
0^5+5^2+\lfloor1225/7\rfloor=0+25+175=200.
\]

The proof introduces `n ≤ 200` and `0 < n`, derives `1 ≤ n`, then applies `interval_cases`. Its 200 explicit branches correspond exactly to the positive interval. The target at `n = 0` is vacuous because of the positivity premise; the candidate does not silently omit a required witness there. No statement for `n > 200` is used or proved.

## Trust review and remaining gates

The executable candidate contains one reduction import, two theorem-local recursion/heartbeat resource options, the exact theorem declaration, introductions, the lower bound, `interval_cases`, and explicit witnesses whose conjunctions are discharged by ordinary `norm_num`.

It contains no extra axiom, admission, `native_decide`, custom metaprogramming, shadowed definition, or additional theorem. The imported parent retains its catalog placeholder; the candidate never invokes that theorem. H1 itself unfolds to the displayed arithmetic proposition and the two witness constraints. The resource options do not change the trusted proof rules.

The independent review command exited zero:

```bash
python3 -I review_a338686.py /path/to/proofs/oeis-a338686.R1.H1.lean \
  --sources source \
  --witnesses /path/to/oeis-a338686.R1.H1.witnesses.json \
  --output REVIEW.json
```

`REVIEW.json` preserves all 200 witnesses, summands, quotient/remainder identities, and lower-bound results. The review is bound to the exact proof hash above; changed bytes require renewed review.

Before acceptance, the same bytes must pass pinned Lean compilation, the exact-target guard, the actual transitive allowed-axiom audit, and the unchanged official checker. The approved scope is **the existing finite H1**. H2 and the full unbounded conjecture remain separate.
