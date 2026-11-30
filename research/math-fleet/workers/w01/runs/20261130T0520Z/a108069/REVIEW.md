# Independent review: A108069 factorial-pair attainment

## Verdict and identity

**PASS: exact source, the unrestricted cutoff argument, finite-filter equivalence, and the complete 36-pair calculation.** The reviewed candidate proves attainment of four representations at `n = 720`, conditional on the forthcoming Lean and official-checker results. This review does not claim those runtime results or the universal upper bound.

| Identity | Value |
|---|---|
| Exact obligation | `oeis-a108069.R1.H1` |
| Candidate path | `proofs/oeis-a108069.R1.H1.lean` |
| Candidate SHA256 | `b355b5905abe4b964c77ad3869023e70fffa835ec2c1bbe5fba10bd7ded9a615` |
| Candidate Git blob | `d43219a816cefcb997ba17d0c4404a60e54f9c88` |
| Candidate bytes | 2,261 |
| Source commit | `bd52a2fbaba43da1b990159816cfa1637ca36f15` |
| Reduction blob | `bca197938ab8d8e64a3512c2203e583305d68fd8` |
| Statement blob | `ab72b74896e30fac993148732d871c82d70030b4` |
| Existing A108068 proof blob | `c60ddfc64baff71f1bec23b2be7805d1c7f6e5a4` |
| Detailed review SHA256 | `a528b2ebb279de65e58bdc6ff935e4192307455f2988f4181f10ad8b63881790` |

The statement, reduction, and existing A108068 proof were independently fetched from the selected repository at the fixed source commit. The candidate includes explicit attribution for the adapted cutoff argument. The first two helper bodies match that existing source; their reuse is not counted as a new mathematical result. Their logic was also reviewed directly below.

## Exact target and conventions

The [registered reduction](https://github.com/tharunekam/open-math-agents/blob/bd52a2fbaba43da1b990159816cfa1637ca36f15/reductions/oeis-a108069.R1.lean) defines:

```lean
def H1 : Prop := 4 ∈ Set.range a
```

The [registered sequence](https://github.com/tharunekam/open-math-agents/blob/bd52a2fbaba43da1b990159816cfa1637ca36f15/statements/oeis-a108069.lean) is:

```lean
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
    (fun p => Nat.factorial p.1 * Nat.factorial p.2 = n)).card
```

The [primary OEIS entry A108069](https://oeis.org/A108069) confirms ordered pairs with both indices at least one and factorial product equal to the index of the sequence. The candidate preserves these conventions. In particular, it excludes index zero even though `0! = 1! = 1`. The H1 target requires the count to equal four for some input; merely displaying four pairs would not suffice without excluding further pairs.

The candidate states exactly `theorem OMA.solution : OMA.R_oeis_a108069_R1.H1` and supplies `720` as the range witness.

## The unrestricted cutoff argument

For every natural number `i`, the candidate proves

\[
7\le i\quad\Longrightarrow\quad 5040\le i!.
\]

The induction is complete:

1. The zero case contradicts `7 ≤ 0`.
2. In a successor case whose predecessor `i` is already at least seven, the induction hypothesis gives `i! ≥ 5040`. Expanding the recurrence gives `(i+1)! = i*i! + i! ≥ i! ≥ 5040`; nonnegativity of `i*i!` justifies the extra summand.
3. Otherwise, `7 ≤ i+1` together with `i < 7` forces `i = 6`, and the remaining statement is the exact equality `7! = 5040`.

Now suppose `i!*j! = 720`. For **arbitrary** natural `j`, factorial positivity gives `1 ≤ j!`. Multiplication by `i!` therefore yields

\[
i! = i!\cdot1\le i!\cdot j!=720.
\]

If `i ≥ 7`, the first lemma would imply `5040 ≤ 720`, a contradiction. Thus `i < 7`. Commuting the product and applying the same lemma proves `j < 7`.

This is an argument for every possible factorial index, not a bounded search used to infer an unrestricted claim. The proof explicitly uses positivity of the other factor; it does not silently cancel a potentially zero natural number.

## Equality of the two finite filters

The proof establishes equality between the filtered products `Icc 1 720 × Icc 1 720` and `Icc 1 6 × Icc 1 6`, with the same predicate `i!*j! = 720`.

- Forward: a member retains the original bounds `1 ≤ i` and `1 ≤ j`. The two cutoff conclusions replace the upper bounds with `i ≤ 6` and `j ≤ 6`. The factorial equation is passed through unchanged.
- Reverse: a member retains both lower bounds and the factorial equation. Its upper bounds at six imply the required upper bounds at 720.

I checked the nested membership projections in the actual Lean source. `h.1.1.1` and `h.1.2.1` preserve the two positive lower bounds in the forward direction; the reverse pattern retains the corresponding `hi` and `hj`. Both coordinates are bounded independently, and the reversed factorial equation is justified by `Nat.mul_comm`.

The equality therefore excludes all larger indices and permits exact counting over 36 ordered pairs.

## Complete independent count

The independent reviewer program recomputed the factorials and all 36 products using exact Python integers, without importing or executing the author's code. For indices one through six, the factorials are `1, 2, 6, 24, 120, 720`.

| `i \ j` | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 2 | 6 | 24 | 120 | **720** |
| 2 | 2 | 4 | 12 | 48 | 240 | 1,440 |
| 3 | 6 | 12 | 36 | 144 | **720** | 4,320 |
| 4 | 24 | 48 | 144 | 576 | 2,880 | 17,280 |
| 5 | 120 | 240 | **720** | 2,880 | 14,400 | 86,400 |
| 6 | **720** | 1,440 | 4,320 | 17,280 | 86,400 | 518,400 |

Exactly four distinct ordered pairs satisfy the predicate:

\[
(1,6),\quad(3,5),\quad(5,3),\quad(6,1).
\]

As a check on the changed domain, admitting zero would additionally give `(0,6)` and `(6,0)`. Both are absent from `Icc 1 6`, as required for A108069. This distinguishes the present count of four from the related nonnegative-index count of six.

The source's final proof unfolds the exact `a 720` count, rewrites by the reviewed filter equality, and uses `decide +kernel` on the reduced finite domain. `REVIEW.json` preserves every one of the 36 products.

## Trust, scope, and remaining verification

The candidate imports only `OMAReductions.R_oeis_a108069_R1`. Its declarations are exactly the three reviewed certificate lemmas and the requested `OMA.solution`. No extra axiom, `sorry`, `admit`, `native_decide`, custom metaprogramming, or use of the parent conjecture occurs. The imported parent has the expected catalog placeholder, but the proof never references its `main` theorem. The target depends on the concrete definition `a`, not the parent placeholder.

The review program binds the actual proof bytes, all independently fetched source blobs, both reused helper bodies, the exact filter-equality type, and the exact final target. Its command exited zero:

```bash
python3 -I review_a108069.py /path/to/proofs/oeis-a108069.R1.H1.lean \
  --sources source --output REVIEW.json
```

Successful Lean compilation, a root-qualified exact-target guard, and the actual transitive allowed-axiom report remain necessary. No kernel verdict is inferred from this source review or from a related previously accepted proof.

The approved mathematical scope is **`a(720) = 4`, hence the existing H1 attainment step**. H2 asserts that every sequence value is at most four. That universal upper bound and the full maximum-value conjecture remain unresolved by this candidate.
