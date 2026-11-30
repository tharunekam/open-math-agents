# A338686: reviewed finite certificate awaiting compilation

This checkpoint prepares the exact existing target `oeis-a338686.R1.H1`: every positive natural `n ≤ 200` has natural `x,y,z` with `y ≥ 1`, `z ≥ 2`, and `x^5 + y^2 + z^2 / 7 = n`. Division is natural floor division.

The proof is `proofs/oeis-a338686.R1.H1.lean`, SHA256 `499b8cd61355648de1c2c0dca6cfd56294cecdba5aa6ba1481cf7655f0d9d613`. Independent review parsed these exact executable bytes and checked all 200 triples, 400 explicit lower bounds, and all quotient/remainder equations. The 170 nonzero remainders are intentional floor cases. Both endpoint cases are included; zero is vacuous under the positivity premise.

`REVIEW.json` and `REVIEW.md` bind the independent mathematical review to the exact proof. `VERIFIER_REVIEW.json` is a separate static review of the branch-scoped wrapper; it is not a successful compiler run. The checker, target guard, runtime pins, and axiom policy are unchanged. `LINT.json` preserves the preliminary local lint result with machine-specific command paths normalized. The author's metadata records its original pre-review state; the separate review files contain the later independent verdicts.

Source snapshots occur once, under `sources/reductions/` and `sources/statements/`, preserving the selected repository's paths. The independent review script expects the two basenames in a flat temporary directory. From the repository root, reproduce the independent review with:

```bash
case_dir=research/math-fleet/workers/w01/runs/20261130T0520Z/a338686
review_sources=$(mktemp -d)
cp "$case_dir/sources/reductions/oeis-a338686.R1.lean" "$review_sources/"
cp "$case_dir/sources/statements/oeis-a338686.lean" "$review_sources/"
python3 -I "$case_dir/review_a338686.py" proofs/oeis-a338686.R1.H1.lean   --sources "$review_sources"   --witnesses "$case_dir/oeis-a338686.R1.H1.witnesses.json"   --output "$review_sources/REVIEW.json"
```

The preserved generator can regenerate the witness table and candidate in a disposable copy of this case directory. Its committed source pins and output hashes are in the author metadata. Neither generator arithmetic nor source review replaces the actual Lean check.

## Other results archived in this publication

- A108069 H1 has now passed the actual unchanged checker at research commit `ef8ef25ef2cc9c58cbc0286302e8ed0820265368`, run `46360681450`, with `[propext, Classical.choice, Quot.sound]`. Its original archive, extracted evidence and independent review are recorded in the sibling `a108069/hosted/` package. A clean proof PR is still pending at this checkpoint.
- A350012 H1 also passed normal PR21 checking at clean head `2573db6932143d4fdac2d5c8a61917ffadff5cdb`, run `46361120807`, with `[propext]`. The verdict artifact and independent review are in `a350012/pr21/`. The workflow's compiled snapshot `146e8ddd963df124ce4fea88c719055ee574a1f8` is a synthetic checkout, not an observed completed repository merge. PR21 remained open and unmerged at 05:43:30 UTC on 2026-11-30.

The next actions are actual compilation of A338686 and preparation of the separate clean A108069 PR, with refreshed coordination fences. H2 and the parent conjecture of each sequence remain outside these finite or attainment results. No new empirical verification record is claimed.
