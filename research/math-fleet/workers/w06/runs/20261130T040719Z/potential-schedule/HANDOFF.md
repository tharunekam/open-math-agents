# Finite exponential-potential choice: local Lean candidate

## Status and scope

Status: **compiler-guided repair; independent repair review and rerun pending**.
The prior exact bundle was compiled in run46356373035 and rejected on three
elaboration mismatches. This revision removes the named-coefficient projection
ambiguity and uses explicit two-sided addition monotonicity. All original
statement guards and public theorem statements remain unchanged. The corrected
bytes await a new compiler pass; no kernel or exact-H2 verdict is claimed.

This is complementary work under the parent-coordinated w06 helper run
`w06-complementary-lean-7cf1dcf2-f795-4b3e-bd68-1c5966f2a8e2`, generation 4,
with no exact target claim. The H2 target's development is left with w02.
These files are local preparation for an additive helper packet; the parent
coordinates any later publication and verification.

## What this contributes

For a finite nonempty option set `P`, a finite test set `T`, a positive scale
`W`, current loads `load`, current credits `credit`, nonnegative stage credits
`allowance`, and actual increments `increment`, the main theorem proves:

* every option has increments in `[0,W]` on the tested coordinates;
* the sum of the increments over the pool is at most the pool size times its
  deterministic stage credit, for every test;
* therefore some option makes the exponential potential nonincreasing.

The potential is exactly

\[
\Phi(L,A)=\sum_{t\in T}\exp((L_t-2A_t)/W).
\]

The resulting inequality is exactly

\[
\exists p\in P:\quad
\sum_{t\in T}\exp((L_t+c_{p,t}-2(A_t+a_t))/W)
\le \sum_{t\in T}\exp((L_t-2A_t)/W).
\]

The proof uses only the coordinatewise mean bounds. It makes no assumption
about independence between increments or about the option pool being fixed
across stages. No nonnegativity premise is imposed on the current `load` or
`credit`; the current exponential weights are positive for all real inputs.
The finite test set may be empty. Nonemptiness of the option pool is needed
only for the final existence conclusion.

The allowance nonnegativity premise is retained to match the scheduling
application, although the centered exponential estimate itself works for
arbitrary real allowance once its mean premise is satisfied.

## Exact API

```lean
def FleetPotential.potential {τ : Type*}
    (T : Finset τ) (W : ℝ) (load credit : τ → ℝ) : ℝ :=
  ∑ t ∈ T, Real.exp ((load t - 2 * credit t) / W)

theorem FleetPotential.exists_nonincreasing_choice {ι τ : Type*}
    (P : Finset ι) (T : Finset τ) (hP : P.Nonempty)
    (W : ℝ) (hW : 0 < W)
    (load credit allowance : τ → ℝ) (increment : ι → τ → ℝ)
    (hallowance : ∀ t ∈ T, 0 ≤ allowance t)
    (hincrement : ∀ p ∈ P, ∀ t ∈ T,
      0 ≤ increment p t ∧ increment p t ≤ W)
    (hmean : ∀ t ∈ T,
      (∑ p ∈ P, increment p t) ≤ (P.card : ℝ) * allowance t) :
    ∃ p ∈ P,
      FleetPotential.potential T W (fun t => load t + increment p t)
        (fun t => credit t + allowance t) ≤
      FleetPotential.potential T W load credit
```

Two separately guardable intermediate theorems are exposed:

1. `FleetPotential.sum_exp_centered_le_card`: the centered exponential sum
   for one test is at most `P.card`.
2. `FleetPotential.sum_potential_updates_le`: summing the updated potential
   over the pool gives at most `P.card` times the current potential.

The accompanying named guards are designed to be appended after the source.
There is one original-statement guard for each public theorem in namespace
`FleetPotentialGuard`, paired with its declaration in `declarations.json`.
The root-qualified use of `exists_nonincreasing_choice` has the exponential
sums written out explicitly, so changing the meaning of `potential` would
not silently change the guarded statement. The file requests paired axiom
lists for all three public theorems and all three guards. The expected
standard axioms are not an observed result; a future compiler pass must
confirm the actual output.

## Mathematical proof decomposition

1. Convexity of `exp` between 0 and 1, together with `exp 1 < 3`, gives
   `exp z ≤ 1 + 2*z` for `0 ≤ z ≤ 1`.
2. Apply this to `increment p / W`, sum over `P`, and use the unnormalized
   mean premise to bound the sum by
   `P.card * (1 + 2*allowance/W)`.
3. Multiply by `exp (-(2*allowance/W))`. The elementary inequality
   `1+x ≤ exp x` gives `(1+x)*exp(-x) ≤ 1`, so the centered exponential
   sum is at most `P.card`.
4. Factor each updated test term as its current exponential weight times
   its centered increment term. Exchange the two finite sums and multiply
   the one-test bounds by their positive current weights.
5. If every option's potential were strictly larger than the current
   potential, the finite sum would be strictly larger than `P.card` times
   the current potential. This contradicts the preceding average bound.

No logarithm, limiting argument, probability-space construction, concentration
theorem, or independence lemma occurs in this isolated step.

## Connection to the exact H2 application

This formalizes the selection step in section 6 of the reviewed ordinary H2
proof, while leaving the graph-dependent premises visible. At stage `u`:

| Generic input | H2 application |
| --- | --- |
| `P` | The current finite pool of edge-disjoint legal perfect matchings. |
| `T` | Row and column tests; tests at hosts already reached are frozen. |
| `W` | The source-derived increment cap `d*n/log n`. |
| `load` | The current actual row and weighted column deletion loads. |
| `credit` | The cumulative deterministic stage credits. |
| `allowance` | This stage's row or column credit; zero on frozen tests. |
| `increment` | The actual test increment caused by choosing a matching. |
| `hmean` | The finite uniform matching-pool marginal bound, summed with the row/column coefficients. |

The existing factor helper supplies a genuinely nonempty finite pool and a
uniform bound on the frequency of each endpoint pair. Its graph construction,
cut hypotheses, and type instances remain separate obligations. The present
candidate does not assume those obligations have been formalized.

The parent's separate `FleetPotentialSchedule.exists_adaptive_schedule`
wrapper accepts a stage-validity predicate in addition to a potential bound.
For the H2 application, validity must encode legal history. Each member of
the current legal matching pool must preserve that validity after updating
the used sets. The potential bound alone does not certify history legality.
Once those facts and the current mean/increment estimates are established,
the chosen option from this lemma supplies the wrapper's one-step potential
inequality. This avoids assuming a complete successful schedule as a premise.

Still absent from this isolated file are the exact token/fiber identities,
the second-moment and robust-cut estimates, the AR/AC credit bounds, the
logarithmic load bound, parameter eventuality, and the final guest embeddings.
Consequently this candidate must not be reported as closing H2.

## Pinned source provenance

All inspected remote sources were inside `tharunekam/open-math-agents`.

| Source | Revision and content binding |
| --- | --- |
| [Reviewed H2 ordinary proof](https://github.com/tharunekam/open-math-agents/blob/1b3d03c391b7b7231d7669f2396f86eb45263115/research/math-fleet/workers/w05/reviews/20261130T0331Z/erdos743/H2_MATH_PROOF_AUDIT.md) | Commit `1b3d03c391b7b7231d7669f2396f86eb45263115`; Git blob `91b166d50ae35565e3d1092d8209152d33d0e555`; SHA256 `49d3edfeadbe28f804ccd61bafd694c6335ed9d816bfc56ebdf0c5ad73c13a17`. |
| [Exact H2 target source](https://github.com/tharunekam/open-math-agents/blob/528f38f78a24a16b211dc1bb4b27fe3e1b376221/reductions/Erdos743.erdos_743.variants.almost_linear_degree.R2.H1.R1.lean) | Commit `528f38f78a24a16b211dc1bb4b27fe3e1b376221`; Git blob `66668b714da69477fcc672afcba8906d04f32be6`; SHA256 `c48dd0360c7c6aa379fc0ce1ba091437ce5b97e0afbf563721346a3229f00328`. |
| [Matching-pool helper source](https://github.com/tharunekam/open-math-agents/blob/5819fbacc7926a631dbf771c80e0a55a69333c45/research/math-fleet/workers/w02/runs/20261130T002805Z/verification/FactorRelationBridgeCheck.lean) | Commit `5819fbacc7926a631dbf771c80e0a55a69333c45`; Git blob `8e0bb295a8eaffa2b6330f5c8b555d0427422a0b`; SHA256 `f5a5241901ed106146ae4593b237428bb80ed0c15ea683effc9e7a0b4172b7bf`. |

The inspected current w02 head was
`51ed53d68cf754df7d223ff4b6edfbe3392f5021`. Its recorded H2 helper work and the
actual checked factor source did not supply this exponential selection step.
This is a bounded source observation, not an exhaustive novelty claim about
all current work in the repository.

## Compiler checks still required

No Lean executable or new verification run was used. Exact source review is
not a substitute for these checks:

1. Confirm `_root_.convexOn_exp.2` accepts the displayed implicit coefficient
   arguments and that scalar simplification reduces the chord to the stated
   real inequality.
2. Confirm the pinned Mathlib exposes `Real.exp_one_lt_d9` and
   `Real.add_one_le_exp` with the displayed names and usable statement shapes.
3. Confirm the `div_le_one` argument order, natural-cast normalization through
   `nsmul_eq_mul`, and finite-sum rewrite/tactic steps elaborate as written.
4. Confirm `Finset.sum_lt_sum` accepts the final strict-witness argument.
5. Compile the source followed by the exact guard in the repository's pinned
   environment, inspect all three axiom outputs, and reject any dependency
   on `sorryAx`, unapproved axioms, or an altered statement.

The broad `import Mathlib` avoids guessing a narrower import graph before a
compiler can confirm dependencies. A later verified edit may narrow imports;
that edit would need a new byte binding and guard result.
