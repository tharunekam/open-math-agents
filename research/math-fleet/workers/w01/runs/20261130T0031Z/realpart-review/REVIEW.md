# Real-part Fourier transfer: independent review

Reviewer: `/root/abel_review`. Scope: review of the existing proposed integration only. No proof implementation, runtime execution, catalog claim or submission.

## Verdict

**A uniform complex Fourier error bound implies the required real-part Fourier bound with the same constant.** This step does not require proving that the full sharp approximant is real-valued (Green's Lemma 4.5). The previously recorded caution is discharged at the finite-algebra/paper-argument level by using both signs of the frequency. The analytic bound and its Lean integration remain unproved.

Reviewed bytes:

- `w01-run/sources/Green65.H2.R1.pending.lean`: SHA256 `22a1fcdbc13ab8929e386fd2b5b248b0f773624779287c8a75fdc74d3fd36f55`; [immutable upstream source](https://github.com/lefttosolve2/open-math-agents/blob/c15056ab4aeb960e8d1c92321cf4e34958d09781/reductions/Green65.green_65.variants.prime_minus_one.R1.H2.R1.lean).
- `w01-run/source-review/SOURCE_FIDELITY.md`: SHA256 `4702b29c5db14e5f102e80b9392d26f028b0ae6a214b79674e3b67311f0d5d68`.

The two hashes were checked with `sha256sum`, exit code 0. No Lean command was run.

## Exact finite identity

Write e(t) = exp(2πit), let E(j) be any complex sequence, and define

~~~text
F_L(η) = Σ_{j=1}^L E(j)e(ηj)
R(j)   = Re E(j)
G_L(η) = Σ_{j=1}^L R(j)e(ηj), regarding R(j) as complex.
~~~

Since the conjugate of e(-ηj) is e(ηj),

~~~text
conj(F_L(-η)) = Σ_{j=1}^L conj(E(j))e(ηj).
~~~

Consequently the exact identity is

~~~text
G_L(η) = [F_L(η) + conj(F_L(-η))]/2.
~~~

If |F_L(ξ)| <= B_L for every real ξ, the triangle inequality and conjugation invariance of the norm give

~~~text
|G_L(η)| <= [|F_L(η)| + |F_L(-η)|]/2 <= B_L.
~~~

There is no factor-two loss. No reality assumption on E or on the sharp approximant was used. For the pending statement, take E(j) = Λ′(j) - Λsharp_T(j). Because Λ′ is real, R(j) is exactly Λ′(j) - Re Λsharp_T(j), matching the inspected conclusion.

The naive expression Re(F_L(η)) is different: with one term E(1)=i and η=1/4, G_1(η)=0 whereas Re(F_1(η))=-1. The two-frequency identity is what resolves the earlier caution.

## Quantifiers and the shifted endpoint

The argument must have both η and -η available with the same bound. The existing requirement of a bound uniform in every real frequency suffices. It retains the same length, cutoff, constant and threshold:

~~~text
∀δ>0, ∃Cδ,Lδ, ∀L≥Lδ, ∀T∈[1,L^(1/48)], ∀η∈ℝ, ...
~~~

A bound at only one fixed frequency, or a threshold depending on η, would not suffice.

For the actual shift, define Q_k(η) = Σ_{n=1}^k R(n+1)e(ηn). Exact reindexing gives

~~~text
Q_k(η) = e(-η)[G_{k+1}(η) - R(1)e(η)].
~~~

Therefore

~~~text
|Q_k(η)| <= B_{k+1} + |R(1)| <= B_{k+1} + |E(1)|.
~~~

The source length is k+1, and the j=1 endpoint remains explicit. This formula is valid at k=0 by exact cancellation. The real-part simplification does not remove the need to bound E(1).

In the existing route, k >= ceil(sqrt(N)) and T <= N^(1/120) imply T <= (k+1)^(1/48). Once N is sufficiently large, the shorter prefix also exceeds the uniform source threshold. The existing O(T³) endpoint bound can be absorbed using T^(19/6) <= k. None of these analytic estimates is proved by the identity above.

## Finite trigonometric polynomial times cosine

For f(n) = Re Σ_{α∈s} bα e(αn) and A = Σ_{α∈s}|bα|, direct expansion gives

~~~text
f(n) cos(2πθn)
  = (1/4) Σ_{α∈s} [
      bα       e(( α+θ)n) + bα       e(( α-θ)n)
    + conj(bα) e((-α+θ)n) + conj(bα) e((-α-θ)n)].
~~~

This is an equality after embedding the real left side into the complex numbers. The four tagged coefficients associated with α have total norm exactly |bα|. Thus the tagged expansion has total norm exactly A. Frequencies need not be distinct; retain the four tagged sums, or collect equal frequencies and use the triangle inequality, which can only decrease the bound.

Applying the frequency-uniform bound for Q_k to each term gives

~~~text
|Σ_{n=1}^k R(n+1) f(n) cos(2πθn)|
  <= A [B_{k+1} + |E(1)|].
~~~

There is no dependence on the number of frequencies, no frequency-separation condition, and no additional constant from either real projection or cosine expansion. The cases of an empty s or A=0 vanish identically. These arguments also require no strict inequality T>1.

## Pinned Mathlib APIs

Every source below was inspected at Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The declarations are integration references, not tested code.

| File | Verified declarations useful here |
| --- | --- |
| [Data/Complex/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Complex/Basic.lean) | `Complex.re_eq_add_conj`: `(z.re : ℂ) = (z + conj z) / 2`; `Complex.conj_ofReal`; `Complex.conj_I` |
| [Analysis/Complex/Circle.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Complex/Circle.lean) | `Circle.starRingEnd_addChar`: for `e : AddChar ℝ Circle`, `starRingEnd ℂ (e x) = e (-x)`; `Circle.norm_coe`; `Real.fourierChar_apply` |
| [Algebra/Star/BigOperators.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Star/BigOperators.lean) | `star_sum`: `star (∑ x ∈ s, f x) = ∑ x ∈ s, star (f x)` |
| [Data/Complex/BigOperators.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Complex/BigOperators.lean) | `Complex.ofReal_sum`; `Complex.re_sum` |
| [Analysis/Complex/Norm.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Complex/Norm.lean) | `Complex.norm_conj`; `Complex.abs_re_le_norm`; `Complex.norm_real` |
| [Analysis/Complex/Exponential.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Complex/Exponential.lean) | `Complex.exp_conj`; `Complex.exp_add` |
| [Analysis/Complex/Trigonometric.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Complex/Trigonometric.lean) | `Complex.exp_ofReal_mul_I_re`; `Complex.norm_exp_ofReal_mul_I`; `Complex.cos_add_sin_I`; `Complex.cos_sub_sin_I` |

The `Circle` APIs fit the actual `𝐞` notation directly. They avoid rebuilding phase conjugation from raw exponentials. The JSON companion records the exact source blob hashes.

## What this review does and does not discharge

The real-part Fourier-comparison concern is resolved as a finite algebraic argument. A separate proof of reality of the sharp approximation is unnecessary solely for this step.

The complex approximation must still match the source definition. Its Gauss-sum conjugation conventions, primitive-character enumeration, finite support and multiplicity remain separate source/formalization requirements. The uniform Fourier estimate, quantitative zero count and endpoint bound remain substantial analytic inputs. No paper reality lemma, analytic result or Lean implementation is claimed proved by this review.

