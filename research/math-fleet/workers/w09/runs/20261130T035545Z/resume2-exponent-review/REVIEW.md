# Independent review: bounded-orbit exponent arithmetic

## Verdict and exact source

**Pass ordinary mathematics and Lean source review, after one source correction.** No mathematical gap or further concrete source correction was identified in the corrected candidate. This is not a compiler, kernel, or actual axiom-dependency result.

- Repository scope: `tharunekam/open-math-agents` only.
- Source: `resume2-counting/BoundedOrbitExponent.lean`.
- Corrected SHA-256: `13042841c7038cbb93e0c9095e00b519bd7ac0e0360092fda5a036ba40d0dbb9`.
- Corrected Git blob: `cbb48dd0011c99fc9f4a65ea8512cfdaaa138f47`.
- Corrected size: 4,356 bytes.
- Five public theorems, all reviewed in full.
- Reviewer: `/root/live_proof_review`, independent of the author `/root`.

## Correction history

The initially submitted source had SHA-256 `9b03d211a25e713c6573f5492b43c74d23a43c3cd4c1383165153b023da2a70d`, Git blob `3e3cdb6613aade33d2b10bb1195051f59103b1e4`, and size 4,352 bytes. Its product-of-powers equality in `count_of_kernel_lifts` used

```lean
rw [Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
```

The left factor already has exponent `(d₁ : ℝ) ^ 2 / 16 + g d₁`. A forward rewrite can therefore match that factor first and expand its inner exponent sum, instead of proving the intended equality between the whole product and the power of the summed exponents. This is a concrete source-level rewrite hazard; no failing compiler diagnostic was generated in this session.

The author independently agreed and made the single correction

```lean
rw [← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
```

The reverse rule matches the complete product and combines its factors. It is also the direction used by the unchanged exact target reduction. Replacing this single `← ` back to the original text reproduces the original SHA-256, proving that the corrected candidate has no other byte changes. The final verdict applies only to the corrected hash above.

## Mathematical review of all five statements

### 1. `degree_square_budget`

For `n = d₁ + d₂`, the exact difference is

`n² - (d₁² + n d₂) = d₁ d₂`.

The variables are natural numbers, so the product is nonnegative after casting to the reals. The proof converts the degree equality, rewrites it, and supplies exactly this nonnegativity fact to `nlinarith`. The cases `d₁ = 0`, `d₂ = 0`, and `n = 0` are included without division or a positive-degree assumption.

### 2. `small_large_exponent_budget`

The assumptions imply `d₁ ≤ n`, hence `g d₁ ≤ g n`. The tuple bound `32 k ≤ d₂` can be multiplied by the nonnegative real `n`. Combining it with the first theorem preserves the precise coefficient `1/16`:

`d₁²/16 + 2nk ≤ (d₁² + n d₂)/16 ≤ n²/16`.

More explicitly, the difference of the claimed right and left sides is

`(d₁ d₂ + n(d₂ - 32k))/16 + (g(n) - g(d₁))`,

where this display is ordinary real arithmetic, not truncated natural subtraction. Every summand is nonnegative under the hypotheses. The Lean proof expresses the same argument without introducing subtraction. The function `g` may take negative values: only monotonicity is used.

### 3. `count_of_kernel_lifts`

The natural counting inequality casts to `f ≤ a m^k`. Monotonicity of natural powers on nonnegative real bases gives

`m^k ≤ (2^(2n))^k = 2^(2nk)`.

The bound for `a` and this power bound can be multiplied because the natural powers and real powers of the positive base two are nonnegative. In particular, nonnegativity of the exponent or of `g d₁` is unnecessary. The corrected reverse `Real.rpow_add` step combines the two factors, and monotonicity in the exponent reduces the goal to theorem 2.

All natural parameters may be zero. For `k = 0`, both natural powers are one, including when `m = 0`. For `n = 0`, the degree split and tuple bound force `d₁ = d₂ = k = 0`; the result reduces to the explicit assumptions on the seed count. No hidden structural assertion is introduced: the numerical counting, seed-count, ambient-order, degree-split, and tuple-length hypotheses are all present.

### 4. `container_overhead_exponent`

The premise `1 ≤ n` implies `1 ≤ sqrt(n)` by monotonicity of the square root. Multiplying `l ≤ 4 sqrt(n)` by `2n ≥ 0` bounds the logarithmic contribution by `8n sqrt(n)`. Multiplying `1 ≤ sqrt(n)` by `65n ≥ 0` bounds the linear contribution by `65n sqrt(n)`.

Thus their sum is at most `73n sqrt(n)`. The exact nonnegative-error decomposition is

`73n sqrt(n) - (2nl + 65n)`

`= 2n(4 sqrt(n) - l) + 65n(sqrt(n) - 1)`.

No lower bound on `l` is needed. At the endpoint `n = 1`, the claimed inequality is exactly `2l + 65 ≤ 73` from `l ≤ 4`.

### 5. `absorb_container_overhead`

The fourth theorem supplies the exponent comparison. Adding the identical real term `n²/16 + g` preserves it, even if `g` is negative. Since the base is two, exponent monotonicity gives the required final upper bound by transitivity. The statement correctly retains `1 ≤ n`; the zero-degree structural case remains outside this helper.

## Lean source and API evidence

The unchanged local target reduction was independently read during this review:

- Local path: `fleet-resume/target-reduction.lean`.
- Same-repository path: `reductions/Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R2.H2.R1.H1.R1.lean`.
- Pinned repository commit: `528f38f78a24a16b211dc1bb4b27fe3e1b376221`.
- Git blob: `6794c43a04cce6cfdead924756ed42efa19fc949`.
- SHA-256: `a1dd496150dc4c80083fef30c8eacaaf2383a80ffc4997f309982b26d237e6c5`.

Its source directly exhibits the relevant patterns: `Real.sqrt_le_sqrt`, `pow_le_pow_left₀`, explicitly instantiated `Real.rpow_mul`, `Real.rpow_natCast`, `Real.rpow_le_rpow_of_exponent_le`, `mul_le_mul`, and the reverse `Real.rpow_add` rewrite. The candidate's natural-power to real-power conversion uses the same explicit arguments, avoiding a second unconstrained rewrite issue there.

The explicit casts and type annotations consistently distinguish natural powers such as `m ^ k` from real powers with real exponents. Each use of monotone multiplication supplies a nonnegative multiplier or factor. The `exact_mod_cast` steps are confined to natural equalities, inequalities, products, and natural powers. The remaining polynomial combinations are suitable for `nlinarith` or `linarith`.

These observations support the source review, but do not establish tactic elaboration at the pinned dependency revision. The final compiler must still check coercion inference, the square-root simplification, power lemma elaboration, all arithmetic tactics, and the actual transitive axiom reports.

## Policy, preservation, and next step

The unchanged existing helper adapter was used only for its pure local source-policy check. Its SHA-256 is `e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf`. No executable directive, placeholder proof, added axiom, non-Mathlib import, or official target declaration appears in the candidate. The static source-policy check passed.

The earlier counting and natural-arithmetic helper hashes, frozen first helper request, frozen first packet manifest, and generator guard/template were rechecked and preserved. The reviewer performed no GitHub write, workflow dispatch, runtime installation, other-repository access, or target-owner operation.

The appropriate next step is a separately reviewed set of explicit type guards and an immutable request through the already established owner-coordinated helper compilation route. Even successful verification of this numerical helper would not prove the large-orbit generator theorem, construct the soluble containers, or close the full H2 target.
