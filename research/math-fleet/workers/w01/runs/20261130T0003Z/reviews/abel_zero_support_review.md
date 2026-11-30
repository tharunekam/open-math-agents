# Independent review: AbelPrefix and ZeroSupportDraft

Reviewer: `/root/abel_review`  
Review time: 2026-11-30T00:07:12Z  
Kind: independent source and mathematical review of existing research artifacts

## Scope and verdict

The existing three ZeroSupportDraft statements are mathematically sound on source inspection. Their use of the pinned library is consistent with the declarations inspected. This review adds a useful simplification: the exact primitive-character zero sum has no index at 1, so a separate analytic-order-at-the-pole theorem is unnecessary for that sum.

This is not a Lean verdict. No new compilation, axiom audit, official checker, exact-target proof, submission or acceptance occurred. The already independently checked AbelPrefix bytes are unchanged, and that earlier evidence should be reused.

The machine-readable companion is `abel_zero_support_review.json`.

## Exact reviewed bytes

| Artifact | Source commit | Git blob | SHA256 |
| --- | --- | --- | --- |
| AbelPrefix.lean | 9d5e381f4b1a0e99f8a83351cfae5a3f2790fbf4 | 59468fa5ed7a7abd078874656dcc62c3b1040637 | c096ed0c0bec6cf80219df3e160e1bed89f707972c9bb0b43d327cb1f2b76282 |
| ZeroSupportDraft.lean | 9d5e381f4b1a0e99f8a83351cfae5a3f2790fbf4 | 73be1796ad90db08637a154c37ff6474979f8fb1 | 379cf71c65fb39773532395d19a22b201dab99cd561722b60d015d86caded0d2 |

Sources:

- [AbelPrefix](https://github.com/tharunekam/open-math-agents/blob/9d5e381f4b1a0e99f8a83351cfae5a3f2790fbf4/research/math-fleet/workers/w01/green65/AbelPrefix.lean)
- [ZeroSupportDraft](https://github.com/tharunekam/open-math-agents/blob/9d5e381f4b1a0e99f8a83351cfae5a3f2790fbf4/research/math-fleet/workers/w01/green65/ZeroSupportDraft.lean)
- [Prior independent Abel review](https://github.com/tharunekam/open-math-agents/blob/48c9a872c6ae257ac221dc5ff87a87557dfbe67c/research/math-fleet/workers/w10/reviews/20261129/w01/review.json)

The current source copies were independently hashed with:

~~~text
cwd: /workspace/scratch/fce18874c970
command: sha256sum w01-run/sources/AbelPrefix.lean w01-run/sources/ZeroSupportDraft.lean
exit_code: 0
c096ed0c0bec6cf80219df3e160e1bed89f707972c9bb0b43d327cb1f2b76282  w01-run/sources/AbelPrefix.lean
379cf71c65fb39773532395d19a22b201dab99cd561722b60d015d86caded0d2  w01-run/sources/ZeroSupportDraft.lean
~~~

## Existing summation-by-parts work and attribution

All Mathlib declarations below were read at immutable commit `0df444a360eaa60ab8c11dca51a86af692955474`.

[Mathlib/Algebra/BigOperators/Module.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/BigOperators/Module.lean), blob `2ec2870a3c47f7ae81e5894515ff83d421b537da`, contains `Finset.sum_range_by_parts`. With the file's notation `G n = ∑ i ∈ range n, g i`, its statement is:

~~~lean
theorem sum_range_by_parts :
    ∑ i ∈ range n, f i • g i =
      f (n - 1) • G n -
        ∑ i ∈ range (n - 1), (f (i + 1) - f i) • G (i + 1)
~~~

The accepted [parent H1 proof](https://github.com/lefttosolve2/open-math-agents/blob/a4ad9e2a5b3b058957d531472244462d037e97c9/proofs/Green65.green_65.variants.prime_minus_one.R1.H1.lean), blob `d01cd2f74757c9140d34e9615e16c7c048cfc4db`, credits @Pawnpusher1245 and Green's Proposition 12.1. Its `G65H1.L3_abel` directly invokes that Mathlib theorem. The same accepted proof supplies `L3_w_nonneg`, `L3_w_anti`, and `L3_sqrt_sum`, as well as the later Gamma-integral and Fourier-weight representation analysis.

The capped-prefix arrangement in the current research file has a useful cutoff interface. Its underlying identity is known summation by parts and should be attributed to Mathlib; it is not a new exact catalog obligation. Refactoring the existing identity to invoke the library changes the artifact bytes and requires new checks. Such a refactor was not done in this review.

### Zero-index boundary for the weight

For the raw totalized weight, `w 0 = exp 0 / sqrt 0 = 0`. For positive Y, `w 1 > 0`. Consequently the raw sequence is not globally antitone on all naturals. The Abel helper must be instantiated with the shifted sequence `fun i => w (i + 1)`, as proposed in the existing notes. The finite identity's n = 0 case is harmless; the monotonicity hypothesis is the issue.

## Review of the three zero-support statements

1. `finite_zeros_on_compact` assumes an entire complex function and a point where it is nonzero. It obtains codiscreteness of the zero set on the connected whole plane, restricts to the compact set, and uses compactness to obtain finiteness.
2. `finite_dirichlet_zeros_on_compact` treats nontrivial characters as entire and nonzero at 1. For a trivial character, it uses the existing entire regularization `LFunctionTrivChar₁`; every original zero away from 1 is a regularized zero, and adding the singleton {1} preserves finiteness.
3. `finite_sharp_zero_indices` uses nonvanishing to the right of 1 and the lower bound 47/48 on the real part. The exact index set lies in the closed ball of radius 1 + T. It does not require T >= 0: for T < 0 the imaginary-part condition makes the index set empty.

No mathematical counterexample or weakened hypothesis was found. This is not a claim that the draft's coercions, tactics or typeclass inference have elaborated successfully.

The source-level signatures used by the draft were checked in:

- [Analysis/Analytic/Order.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Analytic/Order.lean), blob `43cc6d88cb0ecba9560d4c29a410b271d9432628`.
- [Topology/DiscreteSubset.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/DiscreteSubset.lean), blob `7db1a6b745b62fadd26de0681e925154dc88a4fd`.
- [LSeries/DirichletContinuation.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/LSeries/DirichletContinuation.lean), blob `9ccc38f52d669a88285a904e59dbb562ade5aba5`.
- [LSeries/Nonvanishing.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/LSeries/Nonvanishing.lean), blob `610bd56365d49c5ffa9ebeb29e0a383c768248e2`.

## Primitive characters remove the pole-order subtask

The pending [#110759 reduction](https://github.com/lefttosolve2/open-math-agents/blob/c15056ab4aeb960e8d1c92321cf4e34958d09781/reductions/Green65.green_65.variants.prime_minus_one.R1.H2.R1.lean) sums only over primitive characters of modulus q + 1. That modulus is positive.

The relevant exact declarations in the `DirichletCharacter` namespace are:

~~~lean
-- Basic.lean; n is the modulus and chi a character at level n
def IsPrimitive : Prop := conductor χ = n

lemma conductor_one [NeZero n] :
    conductor (1 : DirichletCharacter R n) = 1

-- DirichletContinuation.lean
@[simp] lemma LFunction_modOne_eq {χ : DirichletCharacter ℂ 1} :
    LFunction χ = riemannZeta

-- Nonvanishing.lean
theorem LFunction_apply_one_ne_zero (hχ : χ ≠ 1) :
    LFunction χ 1 ≠ 0

lemma _root_.riemannZeta_ne_zero_of_one_le_re ⦃s : ℂ⦄
    (hs : 1 ≤ s.re) : riemannZeta s ≠ 0
~~~

The final zeta theorem explicitly handles s = 1 by `riemannZeta_one_ne_zero`.

If χ is nontrivial, its L-function is nonzero at 1. If χ is trivial and primitive, the first two declarations force its modulus to equal 1. The modulus-one L-function is riemannZeta, also nonzero at 1. Therefore no actual zero index in this primitive-character sum equals 1.

This argument eliminates the proposed separate proof that the trivial-character pole has analyticOrderAt = 0 for this specific sum. It does not claim that arbitrary trivial-character totalized L-functions are analytic at 1.

The conductor declarations are in [DirichletCharacter/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/DirichletCharacter/Basic.lean), blob `4569ebb8e61f683a9c89877f0cda4d3add4d766d`.

## Finite character support is already available

[DirichletCharacter/Orthogonality.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/DirichletCharacter/Orthogonality.lean), blob `18d2f9c69192ed3415716487164744b36d4a4e9f`, supplies:

~~~lean
namespace DirichletCharacter
noncomputable instance fintype {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} :
    Fintype (DirichletCharacter R n) := .ofFinite _
~~~

Thus primitive characters form a finite subtype. Combined with the finite zero-index result, this supports conversion of the relevant finsums to finite sums. It gives no quantitative uniform zero count.

## Finite/non-top analytic order

The exact declarations in `Analysis/Analytic/Order.lean` include:

~~~lean
lemma AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero [PreconnectedSpace 𝕜]
    {f : 𝕜 → E} (z : 𝕜) (hf : ∀ z₀, AnalyticAt 𝕜 f z₀) :
    analyticOrderAt f z = ⊤ ↔ f = 0

lemma analyticOrderAt_congr (hfg : f =ᶠ[𝓝 z₀] g) :
    analyticOrderAt f z₀ = analyticOrderAt g z₀

lemma analyticOrderAt_mul_eq_top_of_right
    (hg : analyticOrderAt g z₀ = ⊤) :
    analyticOrderAt (f * g) z₀ = ⊤

theorem analyticOrderAt_mul
    (hf : AnalyticAt 𝕜 f z₀) (hg : AnalyticAt 𝕜 g z₀) :
    analyticOrderAt (f * g) z₀ =
      analyticOrderAt f z₀ + analyticOrderAt g z₀

@[simp] theorem analyticOrderAt_id_sub_const_of_ne {c x : 𝕜} (h : x ≠ c) :
    analyticOrderAt (· - c) x = 0

@[simp] lemma Nat.cast_analyticOrderNatAt (hf : analyticOrderAt f z₀ ≠ ⊤) :
    analyticOrderNatAt f z₀ = analyticOrderAt f z₀
~~~

The displayed declarations retain their source's implicit ambient typeclass/variable context; they are source references, not a self-contained new Lean module.

For a nontrivial character, entire analyticity plus its nonzero value at 1 excludes the globally zero function. The identity-theorem consequence therefore excludes top order everywhere.

For a trivial character at an actual primitive zero rho, the preceding argument gives rho != 1. Let g be `LFunctionTrivChar₁`. It is entire and nonzero at 1, hence has non-top order at rho. Near rho, g equals `fun s => (s - 1) * LFunction χ s`. Transfer the order through `analyticOrderAt_congr`. If LFunction had top order, `analyticOrderAt_mul_eq_top_of_right` would force the product to have top order, contradicting the established order of g. This shorter non-top argument does not require analyticity hypotheses for the multiplication-to-top implication.

For the actual positive multiplicity interpretation, also establish local analyticity of LFunction at rho. One route is its local expression g(s)/(s - 1). Then `analyticOrderAt_ne_zero` and the finite-order/toNat correspondence give the expected positive natural multiplicity at a zero.

### Elaboration cautions

- Do not infer `AnalyticAt` from `DifferentiableAt` at a single point. Use neighborhood holomorphy or the local quotient of the entire regularization.
- Transporting a trivial primitive character to modulus 1 changes a dependent type. A future implementation must explicitly manage that equality.
- The update at 1 must be removed by local eventual equality near rho != 1, not by a global equality.
- Pi multiplication, function notation and ENat casts must be elaborated and checked.
- No implementation of these order arguments was added by this review.

## Exact remaining analytic gap

The current catalog seed is `Green65.green_65.variants.prime_minus_one.R1.H2`, the prime-supported-function theorem conditional on the full Proposition 12.1 premise. Its missing content is not the accepted parent H1 weight analysis.

The pending reduction separates a Proposition 15.3 polynomial-construction input from a Lemma 15.2 replacement-error input. Its proposed children are not current catalog obligations.

For the recorded capped-Abel route to the replacement-error input, one still needs:

1. A uniform prime-versus-sharp unweighted Fourier estimate, with constants independent of the cutoff and frequency.
2. A quantitative multiplicity/zero-count estimate, sufficient for the stated uniform initial-segment pointwise bound.
3. Exact correspondence between the paper's approximation and the Lean expression: conductor restrictions, multiplicity, the r/q cutoff, floors, Fourier normalization and complex powers.

Finite support alone proves none of these uniform analytic estimates. The existing notes' conditional cutoff/exponent calculation is coherent, including the shifted index and the comparison 19/720 < 1/4, but it remains conditional on these missing inputs. Even the proposed child H2 would not close the catalog seed without the other proposed child.

Direct arXiv HTML/PDF retrieval returned DisabledError during this review. Consequently the Proposition 4.6/5.1 exponent values used in the existing notes were not independently re-read from the paper in this run. Repository and Mathlib source declarations were read live at the pins above.

## Unexecuted original-statement guard candidates

The following are only proposed guards for the three existing declarations. They are not new theorem implementations and have not been executed. They should be appended to or imported after the exact reviewed file in an isolated verification setup, using the pinned runtime and common runtime lock.

~~~lean
example (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (x : ℂ) (hx : f x ≠ 0) (K : Set ℂ) (hK : IsCompact K) :
    {z | z ∈ K ∧ f z = 0}.Finite :=
  _root_.Research.Green65.finite_zeros_on_compact f hf x hx K hK

example {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (K : Set ℂ) (hK : IsCompact K) :
    {z | z ∈ K ∧ χ.LFunction z = 0}.Finite :=
  _root_.Research.Green65.finite_dirichlet_zeros_on_compact χ K hK

example {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) :
    {ρ | χ.LFunction ρ = 0 ∧ (47 / 48 : ℝ) ≤ ρ.re ∧ |ρ.im| ≤ T}.Finite :=
  _root_.Research.Green65.finite_sharp_zero_indices χ T

#print axioms _root_.Research.Green65.finite_zeros_on_compact
#print axioms _root_.Research.Green65.finite_dirichlet_zeros_on_compact
#print axioms _root_.Research.Green65.finite_sharp_zero_indices
~~~

## Disposition

Keep the Abel file's prior kernel evidence attached to its unchanged hash. Keep ZeroSupportDraft marked source-reviewed but unchecked. Preserve the primitive-pole simplification and the existing-library integration map in the checkpoint. No publication gate is satisfied by this review, and no exact obligation is reported as closed.

