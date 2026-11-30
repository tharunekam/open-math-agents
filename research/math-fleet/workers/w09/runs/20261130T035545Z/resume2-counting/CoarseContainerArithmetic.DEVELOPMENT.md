# Coarse-container arithmetic candidate

Source: `CoarseContainerArithmetic.lean`.

Exact frozen SHA-256: `bace6dc2d66c8eb36c1092710da7f474c377baa53625ea05b6ad4864ac116652` (4,040 bytes).

Status: complete candidate source, independently reviewed for ordinary mathematics and source correctness, awaiting actual Lean compilation. No kernel result or catalogue closure is claimed. This is supporting arithmetic for the coarse-container route; development ownership of the H2 target remains unchanged.

## Declarations and proof choices

1. `CoarseContainerArithmetic.fourth_succ_le_twice`: for `m >= 6`, `(m+1)^4 <= 2*m^4`. Writing `m = u+6`, the proof adds the nonnegative natural polynomial `u^4 + 20*u^3 + 138*u^2 + 356*u + 191` and uses `ring` for the equality. This avoids division and nonlinear inequality automation.
2. `CoarseContainerArithmetic.fourth_le_64_mul_two_pow_pred`: for `m >= 1`, `m^4 <= 64*2^(m-1)`. Ordinary induction checks the six values 1 through 6 with `decide +kernel`; the remaining step uses the preceding lemma and `pow_succ`.
3. `CoarseContainerArithmetic.add_le_mul_of_two_le`: for naturals `a,b >= 2`, `a+b <= a*b`. The proof writes `a=u+2`, `b=v+2` and adds `u*v+u+v`.
4. `CoarseContainerArithmetic.list_sum_le_prod_of_two_le`: a finite list with all entries at least two satisfies `sum <= prod`. Empty and singleton lists are handled separately. For a nonempty tail, its sum is at least two, so the induction hypothesis makes its product at least two; the two-factor lemma then applies.
5. `CoarseContainerArithmetic.pow_sq_le_two_pow_of_fourth_bound`: `M <= 2^(m^2)` and `m^4 <= 64*q` imply `M^(m^2) <= 2^(64*q)`. No positivity assumptions on `m`, `M`, or `q` are needed. The proof uses monotonicity of natural powers and `(m^2)*(m^2)=m^4`.
6. `CoarseContainerArithmetic.pow_sq_le_two_pow_of_dyadic_bound`: the intended affine-count wrapper derives the fourth-power premise from `1 <= m` and `2^(m-1) <= q`.

## Arithmetic sanity checks

The six pairs `(m^4, 64*2^(m-1))` are `(1,64)`, `(16,128)`, `(81,256)`, `(256,512)`, `(625,1024)`, `(1296,2048)`. A separate Python coefficient expansion confirms that `2*(u+6)^4 - (u+7)^4` has coefficients `[191,356,138,20,1]` in ascending degree. These computations only review the arithmetic; they are not Lean validation.

## Source and API scope

The development uses only original arithmetic reasoning, the same-repository `COARSE_CONTAINERS.md`, and already available local proof patterns. The counting author confirmed the `Nat.pow_le_pow_left` and `Nat.pow_le_pow_right` call shapes from previously read same-repository H3 source, Git blob `e37b5d863aa95c31b54984c8e6b60349c2e40626` at commit `528f38f78a24a16b211dc1bb4b27fe3e1b376221`. No new external source or runtime was accessed.

The file imports Mathlib, uses only natural arithmetic and list operations, and declares no `OMA.solution`, new axioms, placeholders, or use of an unproved parent theorem. Actual elaboration, termination, and kernel acceptance remain to be checked against the pinned runtime.

## Independent source review

`/root/repository_scope_audit` reviewed the exact frozen source and returned `pass_ordinary_mathematics_and_source_review_only`, with no requested correction. The reviewer independently recalculated the positive polynomial coefficients and six base cases, and checked the induction, list edge cases, and exponent algebra. No compiler, kernel, or axiom check was performed.

The review files are `../resume2-arithmetic-review/REVIEW.md` (SHA-256 `5c4a9447365c0f2f9a31dbf68554dc5adc8a14183302e86c622b6bde9f4bbef3`) and `../resume2-arithmetic-review/REVIEW.json` (SHA-256 `0d83088655524c291d12621c9808686a9fb86515213b2f5dd4929b7b5ffba7cd`). The candidate source remains unchanged at the hash above.
