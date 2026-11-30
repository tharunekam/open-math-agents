# Independent source review: coarse-container arithmetic

## Verdict and frozen source

**PASS for ordinary mathematics and source-level inspection.** No concrete correction is requested. **No Lean compiler, kernel check, or axiom-dependency audit was run.** Exact Mathlib API compatibility and elaboration remain unverified.

Reviewed artifact: `resume2-counting/CoarseContainerArithmetic.lean`

- SHA-256: `bace6dc2d66c8eb36c1092710da7f474c377baa53625ea05b6ad4864ac116652`
- Git blob: `1f2069a5b4cfe49bf1016c46a7306bb51ada924c`
- Size: 4,040 bytes; 121 lines.
- Six theorem statements and all proof bodies were reviewed. The author kept the file frozen, and its hash was rechecked before this verdict.

## 1. Quartic successor inequality

`fourth_succ_le_twice` asserts `(m+1)^4 ≤ 2m^4` for natural m ≥ 6. Setting `u = m-6` and proving `m = u+6` is valid under that hypothesis.

The source avoids natural-number subtraction in the polynomial comparison. It first adds the nonnegative polynomial

`u^4 + 20u^3 + 138u^2 + 356u + 191`

to `(u+7)^4`, then uses the polynomial equality with `2(u+6)^4`. Independent binomial expansion recovered the same coefficient vector `[191,356,138,20,1]`. The inequality and equality are therefore correct over natural numbers, including m = 6.

The uses of `omega`, `Nat.le_add_right`, and `ring` are coherent source steps for the intended goals. Their actual elaboration has not been exercised.

## 2. Uniform quartic/exponential bound

`fourth_le_64_mul_two_pow_pred` proves `m^4 ≤ 64·2^(m-1)` for m ≥ 1.

Reverting the positivity hypothesis before induction gives the induction hypothesis in the needed form. The zero case is impossible. In the successor case, `Nat.succ m - 1 = m` reduces the exponent to m. For m ≤ 5, the six resulting closed inequalities are:

| Original degree | Fourth power | Right side |
| --- | ---: | ---: |
| 1 | 1 | 64 |
| 2 | 16 | 128 |
| 3 | 81 | 256 |
| 4 | 256 | 512 |
| 5 | 625 | 1024 |
| 6 | 1296 | 2048 |

All were independently checked with exact integer arithmetic. The source's `interval_cases` and `decide +kernel` are intended to discharge these finite goals; writing that tactic is not evidence that it has run.

For the remaining branch, m ≥ 6 implies both the induction hypothesis's positivity premise and the first theorem's threshold. Multiplying the induction bound by two, using `pow_succ`, and rewriting `m-1+1=m` gives the next bound. The latter rewrite is justified by m ≥ 6; there is no unchecked natural-subtraction cancellation.

## 3. Two-factor and list sum/product inequalities

`add_le_mul_of_two_le` correctly writes a = u+2 and b = v+2. The product minus the sum is represented by the nonnegative natural expression `uv+u+v`. The displayed additive equality is valid, including a = b = 2.

`list_sum_le_prod_of_two_le` includes the empty list: its sum is zero and product is one. A singleton gives equality.

For a longer list, the induction hypothesis supplies the tail's sum/product bound. Its leading entry is at least two, so its sum is at least two and hence its product is at least two. This justifies applying the two-factor theorem to the current head and the tail product. No separate nonempty-product lemma is silently assumed.

The dependent context after splitting the tail list is consistent: the tail hypothesis and induction result specialize to the chosen constructor. The membership witness built with `List.mem_cons` supplies the required right disjunct.

## 4. Natural exponent chain

`pow_sq_le_two_pow_of_fourth_bound` assumes

`M ≤ 2^(m^2)` and `m^4 ≤ 64q`.

Monotonicity in the base gives the first power inequality. The identity

`(2^(m^2))^(m^2) = 2^(m^4)`

uses `(m^2)(m^2)=m^4`, so the `pow_mul` rewrite and `ring` obligation are mathematically correct. Monotonicity of powers of the positive base two gives the final inequality.

No unnecessary positivity assumption on M, m, or q is needed. In particular, m = 0 gives exponent zero on the left and remains valid under the stated hypotheses. The helper therefore proves a slightly more general natural arithmetic statement than the group application needs.

The source calls `Nat.pow_le_pow_left` and `Nat.pow_le_pow_right` in the intended roles. Their precise signatures under the pinned toolchain must still be confirmed by compilation; this review does not replace that check.

## 5. Dyadic wrapper

`pow_sq_le_two_pow_of_dyadic_bound` combines the quartic bound with

`2^(m-1) ≤ q`.

Multiplication by 64 and transitivity give the exact fourth-power hypothesis required by the previous theorem. Its m ≥ 1 assumption is correctly passed to the quartic estimate. The wrapper does not assert the existence of m or the linear-group order bound; those remain explicit input obligations.

## Scope and remaining verification

The file provides elementary natural-number inequalities. It does not formalize finite subgroup generation, affine groups, wreath embedding, chain enumeration, the container theorem, or H2. It declares no `OMA.solution` and adds no axioms or unproved placeholders.

Outstanding compiler checks include:

- The exact signatures and instances for the Nat power-monotonicity lemmas.
- The reduction accepted by the successor-case `change`.
- Tactic elaboration of `interval_cases`, `decide +kernel`, `omega`, and `ring`.
- Dependent hypothesis transport through the tail-list case split.
- The actual theorem dependency/axiom output after successful compilation.

No mathematical failure was found at any of these points; they are explicitly untested implementation obligations. The author and coordinator were sent this restricted verdict. Any later source edit requires a fresh hash and review of the changed proof.

No external source, other repository, GitHub write, or Lean execution was used in this review.
