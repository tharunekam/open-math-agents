# Bounded-orbit exponent budget

## Result and scope

`BoundedOrbitExponent.lean` is a standalone Mathlib-only candidate containing five proved theorem bodies. It isolates the numerical part of the reviewed ordinary-mathematical transfer in `COARSE_CONTAINERS.md`.

The candidate does not provide the large-orbit generator theorem, construct affine or wreath containers, enumerate orbit partitions, or declare the catalog's H2 solution. Its cardinal bounds take the actual kernel-plus-lifts and order inequalities as explicit inputs. The final overhead lemma takes the already identified logarithm estimate as an explicit input. Those are the precise integration boundaries.

The file is not yet compiled. Independent mathematical and source review is separate from an actual kernel/axiom result.

## Five interfaces

1. `degree_square_budget` proves `d₁² + n*d₂ ≤ n²` when `n = d₁+d₂`. The exact difference is `d₁*d₂`.
2. `small_large_exponent_budget` uses `32*k ≤ d₂` and monotonicity of `g` to prove `d₁²/16 + g(d₁) + 2*n*k ≤ n²/16 + g(n)`.
3. `count_of_kernel_lifts` takes natural-number counts `f ≤ a*m^k`, a small-support bound `a ≤ 2^(d₁²/16 + g(d₁))`, and an ambient order bound `m ≤ 2^(2*n)`. It proves `f ≤ 2^(n²/16 + g(n))` after coercion to the reals.
4. `container_overhead_exponent` takes `n ≥ 1` and `l ≤ 4*sqrt(n)` and proves `2*n*l + 65*n ≤ 73*n*sqrt(n)`. In the intended use, `l` is the base-two logarithm.
5. `absorb_container_overhead` applies that estimate to a real exponential cardinal bound.

Neither `g` nor its values are assumed nonnegative. The monotonicity input supplies exactly `g(d₁) ≤ g(n)`; positivity is used only for natural-number factors, powers of two, and the square root. The small/large budget also includes the empty-support and `k=0` cases. The overhead absorption is deliberately restricted to `n ≥ 1`; the target's degree-zero case is supplied separately by its local counting premise.

## Source and proof provenance

The numerical argument was derived in this run's `COARSE_CONTAINERS.md`, committed in the sole selected repository at `7410370fefec79f61127bd15e7ad28d14ca948ee` and subsequently independently reviewed at the exact note hash.

The real-power API pattern is already present in the unchanged same-repository target reduction:

`reductions/Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R2.H2.R1.H1.R1.lean`

at commit `528f38f78a24a16b211dc1bb4b27fe3e1b376221`, Git blob `6794c43a04cce6cfdead924756ed42efa19fc949`. Its exact local copy is `fleet-resume/target-reduction.lean`. In particular, the candidate uses the same `Real.rpow_mul`, `Real.rpow_natCast`, `pow_le_pow_left₀`, and exponent-monotonicity pattern.

Independent review identified a rewrite-direction hazard in the first source version: forward `Real.rpow_add` could expand the sum in the first factor before reaching the intended outer sum. The candidate now uses the source reduction's reverse rewrite to combine the two factors. This is a source-level correction; no compiler result is inferred from it.

All source inputs and publication paths belong to `tharunekam/open-math-agents`. There was no other repository read, runtime installation, or target-policy change.

## Integration sequence

First compile this exact source with full explicit type guards and actual axiom reports through the existing helper route. Then instantiate the first counting theorem using the checked kernel-plus-lifts family estimate and the existing soluble-order bound. Instantiate the overhead theorem only after the actual labelled-partition and container cardinal inequalities are formalized. The structural group theory and the large-orbit generation input remain substantive obligations.
