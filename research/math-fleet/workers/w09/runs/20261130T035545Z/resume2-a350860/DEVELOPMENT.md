# Explicit finite proof candidate for oeis-a350860.R1.H1

## Exact scope and status

The candidate file is `proofs/oeis-a350860.R1.H1.lean`. It imports the existing reduction and declares exactly

```lean
theorem OMA.solution : OMA.R_oeis_a350860_R1.H1 := by
```

The imported proposition is

```lean
∀ n : ℕ, n ≤ 200 →
  ∃ w x y z : ℕ, 81 * n = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2
```

The source contains explicit witnesses for all 201 integers from 0 through 200. It introduces the exact premise, records the natural-number lower bound, uses `interval_cases n`, and closes each concrete witness equation with ordinary `norm_num`. It uses the same local numeric recursion and heartbeat options as the supplied successful PR 1 proof pattern.

All 201 equations were evaluated with exact Python integers during generation. The repository's unmodified static linter passes, with `ok: true`, no errors, and the exact expected target. Independent review by `/root/live_proof_review` then checked all 201 proof branches directly, matched them against the witness table, and confirmed the exact H1 and endpoints without requesting changes. Its hash-bound record is `resume2-a350860-review/REVIEW.json`, SHA-256 `ea29fe7ebee3dd29db59fdfc2631d0aee44e7f84121f8d713a3b38568cfd1549`. **No local Lean runtime was available or invoked. Successful elaboration, kernel acceptance, CI, and merge are not claimed here.**

This is only the already-existing finite H1 step. The `n > 200` H2 step and the full conjecture are outside the result. The reduction and original statement were not edited. No external write or GitHub mutation was made by this worker.

## Witness construction and completeness

The deterministic generator first searches for a scaled representation

`n = w^4 + a^4 + b^2 + c^2`.

It turns such a representation into `(w,x,y,z) = (w,3a,9b,9c)`. This works because `(3a)^4 = 81a^4` and `(9b)^2 = 81b^2`. Among available scaled witnesses, it chooses one minimizing the largest coordinate, then the coordinate sum, then the tuple lexicographically.

Scaled witnesses cover 196 cases. For the other five, the generator exhausts the bounded possibilities for `w` and `x` and tests the remaining quantity for a sum of two squares. These cases and their selected witnesses are:

| `n` | `w` | `x` | `y` | `z` | Both sides of the required equation |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 23 | 1 | 5 | 14 | 31 | 1863 |
| 44 | 1 | 7 | 11 | 31 | 3564 |
| 71 | 1 | 5 | 41 | 58 | 5751 |
| 79 | 1 | 7 | 14 | 61 | 6399 |
| 184 | 0 | 10 | 2 | 70 | 14904 |

The endpoints are explicit: `n = 0` uses `(0,0,0,0)`, and `n = 200` uses `(0,0,90,90)`. Every witness is nonnegative and satisfies `y ≤ z`, although the imported target requires only existence and does not impose that ordering. Across the whole table, the coordinate maxima are `w = 3`, `x = 10`, `y = 90`, and `z = 108`.

All search bounds are integer bounds. The fourth-root helper verifies `r^4 ≤ n < (r+1)^4`. The square-pair loop checks `0 ≤ y ≤ z` by iterating through `y^2 ≤ n/2`, taking the integer square root of the residual, and verifying the equality exactly. The output records each selected tuple and both sides of its equation.

The Python search supplies the witness literals only. The submitted Lean file contains no generator, runtime search, external data read, or special evaluator. Its 201 numeric equations are ordinary Lean proof obligations after case splitting.

## Reproduction and evidence

Run the generator from the workspace with

```text
python3 resume2-a350860/generate_witnesses.py
```

It deterministically writes the proof, `witnesses.json`, and `generation_result.json` beneath `resume2-a350860`. The other evidence is:

- `lint_result.json`: the unchanged repository linter's successful JSON result.
- `preflight_inputs.json`: SHA-256 confirmation that the linter and catalogue were copied byte for byte from the already-materialized same-repository sources.
- `MANIFEST.json`: target, source pin, coordinate bounds, verification status, and file hashes.

Only `proofs/oeis-a350860.R1.H1.lean` is the proposed canonical proof submission. The generator, witness table, manifest, and copied preflight inputs are evidence and local working material.

The candidate source is frozen at SHA-256 `f881c24381765efe08fad7058e8ce7bad8bc48e218db4497cd62d817e60f577b`, Git blob `ce5c1bcfcc38d2b18222033f7bfe929295671551`, with 8,966 bytes. The witness table has SHA-256 `b5539ae5195735af75c7effcdf410b16ff381b4c5cf9040184472bd75ab93799`; the generator has SHA-256 `83443b7d5721309b3ec05fed6b6a24e76f7158768822a9ee5f4caca43ebcfa03`.

## Pinned source identity

The coordinator supplied the exact same-repository sources at commit `3203d50bc2849586d20b24686804382926d0bab6`:

| Source | Git blob | SHA-256 |
| --- | --- | --- |
| `reductions/oeis-a350860.R1.lean` | `321f8f303deb7fdc4a46d6f3603291dde00015ab` | `6a46dd696214154ecb9e405c38912b7ad47dbfd005ef3389c4cf66871605831e` |
| `statements/oeis-a350860.lean` | `c42fc8044695eaa940e6e06ffe7a28897eadf7d5` | `359216464f16544c0aaf2b3d743aba34524ee0b8f1ee9f60eea8a722a85fec6f` |

The reduction H1 includes zero; no positivity premise was added. The proof does not use the original statement's `main` theorem or either reduction proof as a premise. It supplies the exact imported H1 proposition directly.

Source links: [existing reduction](https://github.com/tharunekam/open-math-agents/blob/3203d50bc2849586d20b24686804382926d0bab6/reductions/oeis-a350860.R1.lean), [existing statement](https://github.com/tharunekam/open-math-agents/blob/3203d50bc2849586d20b24686804382926d0bab6/statements/oeis-a350860.lean).
