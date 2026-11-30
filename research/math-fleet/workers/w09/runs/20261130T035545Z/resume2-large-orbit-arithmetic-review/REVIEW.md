# Independent review: large-orbit recurrence arithmetic

## Verdict

Pass for ordinary mathematics and Lean source review only. No concrete correction was identified, and no source bytes were changed.

The reviewed bundle is LargeOrbitCostArithmetic.lean, SHA-256 3dc635abb78f49aaf8d03acd3ef3307668f1a228068abb1cc431a99f62dc06f6, 9,082 bytes. Its extension is LargeOrbitCostExtension.lean, SHA-256 452750fc9c1f179feb81496dcb8bc6c00e68e15a0dcfe8430f6753a8d88dd78b, 5,041 bytes.

This review covers all nine new proof bodies and verifies that the six prior arithmetic lemmas are preserved exactly. There was no Lean runtime invocation, compiler acceptance, kernel verification, or actual axiom-report inspection. Current public documentation supports the inspected square-root interfaces, but does not certify the pinned dependency version used by the verification workflow.

## Exact assembly and source policy

The bundle is exactly the frozen CoarseContainerArithmetic.lean bytes, one newline, then the extension bytes. The old source has SHA-256 bace6dc2d66c8eb36c1092710da7f474c377baa53625ea05b6ad4864ac116652 and occurs once. The new namespace contains nine public theorems, for fifteen public proof bodies in total. No new imports, axioms, generated declarations, or verification requests were introduced by this extension.

The unchanged existing helper adapter, SHA-256 e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf, accepted the source under its lexical source policy. That result concerns text policy, not mathematical validity or elaboration.

The independent script check_arithmetic.py records exact integer and rational calculations and the byte comparisons in BYTE_AND_ARITHMETIC_CHECKS.json. It has no Lean invocation and does not install, discover, or import a Lean runtime.

## Mathematical and source review of the nine new lemmas

1. **cubic_le_64_mul_two_pow_pred.** The m=1 and m=2 cases give 8<=64 and 27<=128. For m>=3, writing m=3+t gives the independently expanded identity

       (t+3)^4 - (t+4)^3 = t^4 + 11*t^3 + 42*t^2 + 60*t + 17.

   All coefficients are nonnegative, so the old fourth-power bound applies. The Lean proof supplies the equality explicitly with ring; omega needs only natural nonnegativity and addition to obtain the comparison. The predecessor exponent is safe because the theorem assumes m>=1. The interval split also rules out m=0.

2. **dyadic_primitive_cost.** From x<=m and m>=1, the square-root input satisfies 1+x<=(m+1)^2, with m+1 nonnegative. Therefore sqrt(1+x)<=m+1. Multiplication by m(m+1) is permitted because this natural cast product is nonnegative. Increasing the remaining factor m to m+1 gives the cubic, bounded by 64*r through the dyadic lower bound. The explicit casts in the source match these natural inequalities. No lower bound for x is needed because Lean's real square root is zero on nonpositive inputs.

3. **sqrt_small_relative_to_degree.** With r>=2, both 3*r/4 and r*(9*r-16) are nonnegative. The exact difference (3*r/4)^2-r is r*(9*r-16)/16. Hence 1+x<=r implies the required square comparison. The source supplies exactly this nonnegative product before nlinarith. No positivity of x is required.

4. **sqrt_sum_le_product.** The assumptions x>=0 and y>=1 give x*(y-1)>=0, hence x+y<=(1+x)*y. Square-root monotonicity applies. The first multiplicative factor 1+x is nonnegative, as required by the square-root multiplication API. The equality direction and explicit second argument y match the documented interface.

5. **recurrence_256.** Let q=sqrt(1+x). The two budget assumptions imply

       (a+256)*q <= 64*r + 256*(3*r/4) = 256*r.

   The proof then multiplies the square-root product comparison by k>=0, applies the cost inequality after multiplication by q>=0, and multiplies the combined budget by s>=0. Thus every order-preserving multiplication has its needed sign premise. Neither a>=0 nor a separate sign assumption on r is necessary for the stated implication; no proof step multiplies by either of them. The proof avoids square-root division entirely, including at zero.

6. **recurrence_256_of_dyadic.** This is the direct substitution a=m(m+1) into the previous theorem, with the two budgets supplied by the dyadic and relative-degree lemmas. The real premises x<=m and 1+x<=r are explicit; the source does not pretend to prove them as logarithm facts. Its y>=1 premise is also explicit.

7. **primitive_256_of_dyadic.** The source casts the ordinary natural bound k<=m(m+1), combines it with sqrt(x)<=sqrt(1+x), and uses nonnegative factors in mul_le_mul. The dyadic lemma gives the stronger constant 64; multiplication of 64<=256 by the nonnegative natural degree cast completes the weaker stated bound. Negative x is harmless because the square root is total and nonnegative.

8. **threshold_square_root.** The exact integer identity is 8192^2=67108864, independently recomputed. The square-root-of-square rewrite returns the absolute value, whose sign is discharged numerically. There is no approximate floating-point calculation.

9. **tuple_budget_at_threshold.** Substitution of the preceding equality gives 8192*k<=256*n. Since 8192=32*256, real linear arithmetic yields 32*k<=n and the natural cast conversion is exact. The n=0 case forces k=0 automatically; no exceptional empty-degree branch is lost.

## API evidence and limits

I independently opened the current official [Mathlib square-root documentation](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Real/Sqrt.html). It supports the conjunction form of Real.sqrt_le_iff, unconditional monotonicity, the nonnegative-first-factor and explicit-second-factor arguments of Real.sqrt_mul, and the absolute-value output of Real.sqrt_sq_eq_abs. The adjacent compatibility page was also followed to this official page. No Mathlib repository source link, other project checkout, or proprietary source was read.

The statements and local tactics remain obligations for the actual pinned Lean environment. In particular, source inspection cannot establish successful elaboration of Nat.exists_eq_add_of_le, interval_cases, exact_mod_cast, or the nonlinear tactic calls in that environment. I found no concrete interface mismatch requiring a source edit. An actual accepted adapter run with all required guards and axiom reports remains a distinct gate.

## Scope of what this candidate establishes

The new lemmas express and solve a real/natural arithmetic recurrence. They do not construct an abelian normal series, prove an induced-module generation estimate, assign a valid group-theoretic cost to a series, or establish the desired generator bound for permutation groups.

The final number is the logarithmic threshold 67108864=(32*256)^2. To use a degree threshold C=2^67108864, a later proof still has to justify the logarithm inequalities, connect the arithmetic cost to actual ordinary generating tuples, and carry out the transitive and intransitive kernel/filtration argument. The independent series-certificate candidate addresses tuple assembly separately; its validity is not assumed in this arithmetic review.

No frozen request, helper, workflow, branch, or target was edited during this review.
