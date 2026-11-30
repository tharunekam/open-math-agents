# Independent review: A350012 finite step

## Verdict and exact artifact

**PASS: source semantics and every explicit arithmetic witness.** This review approves the exact candidate below for compilation and the unchanged official checker. It does not claim a Lean verdict, an actual transitive axiom report, an accepted submission, or the unbounded conjecture.

| Identity | Value |
|---|---|
| Exact obligation | `oeis-a350012.R1.H1` |
| Candidate path | `proofs/oeis-a350012.R1.H1.lean` |
| Candidate SHA256 | `90002f795d0a2740d3466c0b792f568350a00d061a20c5b6b7d8fa6d0846dca0` |
| Candidate Git blob | `aebaa7f2f530abd987f6960c64892757a44487ad` |
| Candidate bytes | 8,778 |
| Current source commit | `bd52a2fbaba43da1b990159816cfa1637ca36f15` |
| Reduction blob | `2b23eed404b0b044eb8a894913222234756aa213` |
| Statement blob | `590d9b6a04b338a8ef7193478fedad1b17e6ee4c` |
| Detailed review SHA256 | `fba1567a6074239278fa283aa6a36313a3e04fbb1caf5bcea2205a4b92f8c694` |

The reviewer fetched the [registered reduction](https://github.com/tharunekam/open-math-agents/blob/bd52a2fbaba43da1b990159816cfa1637ca36f15/reductions/oeis-a350012.R1.lean) and [parent statement](https://github.com/tharunekam/open-math-agents/blob/bd52a2fbaba43da1b990159816cfa1637ca36f15/statements/oeis-a350012.lean) independently. Both files have identical bytes and Git blobs at the earlier source commit `127ba4d24a4e46b35eb664a7ee10a3d6579cf554`. The auxiliary witness table was refreshed to the later commit; its source provenance was reconciled through those independent reads.

## Exact statement and source fidelity

The registered `H1` is:

```lean
∀ n : ℕ, n ≤ 200 →
  (0 < n →
    ∃ x y z w : ℕ,
      8 * x ^ 4 + 2 * y ^ 2 + z ^ 2 + 4 ^ w = 2 * n)
```

The candidate states precisely `theorem OMA.solution : OMA.R_oeis_a350012_R1.H1`. It imports only `OMAReductions.R_oeis_a350012_R1`; it does not restate a weaker target.

The [primary OEIS entry A350012](https://oeis.org/A350012) defines representations by nonnegative integers in the expression `4*x^4 + y^2 + (z^2 + 4^w)/2` and conjectures existence for every positive integer. The doubled equation in the registered statement correctly expresses the exact quotient. Zero coordinates are permitted. The entry reports empirical verification through one million. Consequently this candidate is a formal certificate for an existing finite step, without a new numerical-range record or a claim to solve the parent conjecture. A domain-restricted search retrieved the OEIS entry and its internal version; a direct page-open request returned HTTP 403.

The review checks both the doubled equality and the original expression with Python `Fraction`, so integer division cannot conceal an odd numerator. All 200 numerators `z² + 4^w` are even.

## Complete independent witness replay

The reviewer wrote `review_a350012.py` independently and did not import or execute the author's generator. It parses the **actual Lean candidate**, strips nested comments safely, and matches its entire executable source against the reviewed skeleton. That full match excludes extra declarations, hidden helper definitions, changed theorem types, additional tactics, and trailing code.

Exactly 200 tuple branches were extracted. They were interpreted as the cases `n = 1, ..., 200` after the source supplies the bounds `1 ≤ n` and `n ≤ 200`. For each branch the reviewer recomputed every exponent and sum using exact Python integers, checked all four coordinates are natural numbers, verified the doubled equation, and verified the original rational equation. The separately supplied witness JSON was then compared with the source-extracted tuples; it is auxiliary evidence, not the source of the correctness checks.

Results:

- **200 of 200 equations passed**, with no missing or extra branch.
- **800 of 800 coordinates** are nonnegative integers.
- Every original rational expression equals the corresponding integer `n` exactly.
- Maximum coordinates across the supplied tuples are `(1, 12, 19, 4)`.
- The ordered witness table agrees with the actual Lean source in every row.
- `REVIEW.json` retains all 200 tuples, the four doubled summands for each, their total, and the exact quotient.

Boundary examples:

| Case | Witness `(x,y,z,w)` | Doubled equation |
|---|---|---|
| `n = 1` | `(0,0,1,0)` | `0 + 0 + 1 + 1 = 2` |
| `n = 200` | `(0,0,12,4)` | `0 + 0 + 144 + 256 = 400` |

There is no mathematical obligation to produce a witness at `n = 0`: `H1` assumes `0 < n` before asking for one. The proof's `have hlow : 1 ≤ n := hpos` preserves that assumption. The finite case split supplies exactly the positive range. The sibling `H2` still asks for every `n > 200` and is not used or established here.

## Trust and dependency review

The entire candidate consists of one permitted reduction import, two theorem-local resource options, the exact theorem declaration, introductions and a lower bound, `interval_cases`, and literal witnesses discharged by ordinary `norm_num`.

No extra axiom, `sorry`, `admit`, `native_decide`, custom metaprogramming, unsafe declaration, shadowing declaration, or invocation of the parent conjecture occurs in the candidate. The imported parent statement retains its catalog placeholder, but the candidate never references that theorem as evidence. `H1` itself unfolds to the arithmetic proposition above. The options increase recursion and heartbeat budgets; they do not change the trusted proof rules.

This is a static dependency review. A successful compile and the actual transitive axiom report remain necessary to establish that the elaborated proof depends only on the allowed axioms. Those checks must be bound to the exact candidate SHA256 recorded above.

## Reproduction and remaining gates

From a directory containing the review package and candidate artifacts:

```bash
python3 -I review_a350012.py /path/to/proofs/oeis-a350012.R1.H1.lean \
  --sources source \
  --witnesses /path/to/oeis-a350012.R1.H1.witnesses.json \
  --output REVIEW.json
```

The independent review command exited zero. Its expected proof and source Git identities are fixed in the script. Review is invalidated by changed proof bytes; a new candidate requires a new exact-source review.

Before acceptance, retain the pinned Lean compilation, root-qualified target guard, actual allowed-axiom audit, unchanged official checker verdict, and selected-repository PR/head/merge evidence. The approved scope is the existing finite `H1` only.
