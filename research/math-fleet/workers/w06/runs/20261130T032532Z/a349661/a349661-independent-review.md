# Independent review: A349661 finite catalog step

**Verdict: source and semantic review passed; Lean verification is pending.**

Reviewer: `/root/github_status`. Proof author: `/root/exact_target`. The reviewer did not author the candidate.

## Exact artifact

- Target: `oeis-a349661.R1.H1`
- Proof: `target-analysis/oeis-a349661.R1.H1.lean`
- SHA256: `7d92e0118a5e797a76ffcad84912582eb0b26227dfaa138839ced14851fb8d1a`
- Bytes: 8841
- Source repository and commit: `tharunekam/open-math-agents` at `528f38f78a24a16b211dc1bb4b27fe3e1b376221`.

The candidate proves the existing statement: for every natural number `n` with `0 < n <= 200`, there exist natural `x,y,z,w` with `2*x^4 + 2*y^2 + z^2 + 4^w = 2*n`.

## Review performed

I compared the candidate with the pinned statement and reduction. Its declaration has the exact existing H1 type. It preserves all domains, quantifiers and endpoint conditions. The `0 < n` hypothesis gives `1 <= n` in the natural numbers. Splitting the interval yields the 200 positive cases.

I independently extracted all 200 ordered witness quadruples directly from the Lean source and verified every equation using exact integer arithmetic. This check did not trust the generator or its separate JSON output. The proof uses ordinary `interval_cases` and `norm_num`, with no additional axioms, `sorry`, `admit`, unsafe declarations, native decision procedure, custom elaborators/macros or replacement target definitions.

## Source pins

| Path | Git blob SHA | SHA256 |
|---|---|---|
| `reductions/oeis-a349661.R1.lean` | `5faf7247c9787150c8ed4377c0447892e3f120d8` | `f91490e93c9df7520ac65828c6487bc1638de578f30f3be4ffef985396f62848` |
| `statements/oeis-a349661.lean` | `c45f4ab575fe0e84eee983b3d96384c0dec466dd` | `d4f2bb213e7bd025fbf849936636ef7c1c5826664333dc6258c503c41c79d7d5` |

## Scope and remaining verification

This is a formalization of the existing finite reduction step, not a proof of the all-natural-number parent conjecture or a new empirical range. The original source already reports numerical checks through one million.

This review does **not** claim Lean compilation, an axiom audit, official-checker acceptance, submission or merge. The exact bytes must still pass guarded compilation and the unmodified official checker. A changed proof requires a renewed exact-hash review.

Fork-scoped checks found no proof, alternative closed reduction, matching branch/PR, or status override for this family in the inspected repository. Availability must be refreshed before publication; no other repository's availability is asserted.
