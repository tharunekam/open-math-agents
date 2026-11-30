# API and proof provenance

The only repository scope is `tharunekam/open-math-agents`. No other repository checkout or workspace was read for this candidate. Public official Mathlib documentation is API evidence, not evidence of successful compilation against the pinned dependency.

## Exact same-repository inputs

- `resume2-primitive/PrimitiveSolubleRegular.lean`, SHA-256 `7a0fef8590b57e91ddf096ccdb246db5feff654360ccf43d93fd09ec87bb4604`. The complete `PrimitiveSolubleAction.exists_normal_elem_abelian` theorem declaration is reused unchanged. Its original construction is derived from the repository's H3 proof, blob `e37b5d863aa95c31b54984c8e6b60349c2e40626` at commit `528f38f78a24a16b211dc1bb4b27fe3e1b376221`.
- `resume2-large-orbit-transport/NormalSeriesTransport.inc`, SHA-256 `817f7e4d956197f02815d4b4a2c97bbda1cebc0d3c04e397bc9a13534ca81f0d`. The complete `normal_comap_explicit` and `comap_top_eq_top` declarations are reused unchanged in their original namespace. Their source bundle has independent source/math review `resume2-large-orbit-transport-review/REVIEW.json`, SHA-256 `9756535300093bf5d328351bc75cffc7e774bceed13220f5248becd2c842f086`; it has no compiler acceptance claim.
- `resume2-affine/inputs/PrimitiveSolubleH3.lean` and the reviewed `resume2-affine/TranslationNormalizerAffine.lean` supply the explicit ZMod p scalar construction and the same `Module.card_eq_pow_finrank`, `ZMod.card`, `Nat.card_congr Additive.toMul.symm` pattern. This package adapts that module definition into its own namespace and proves new canonical-rank statements; those new statements still require independent review.
- The same H3 source uses `Subgroup.card_eq_card_quotient_mul_card_subgroup`, `QuotientGroup.quotientKerEquivRange`, and `Group.isSolvable_of_surjective`. The new explicit restricted-kernel equivalence and recursive chain are additional proofs, not existing source conclusions.

## Public official documentation inspected

- https://leanprover-community.github.io/mathlib4_docs/Mathlib/GroupTheory/Coset/Card.html
  Confirms the actual quotient order formula `Nat.card G = Nat.card (G / N) * Nat.card N` and the finite quotient instance. The formula itself does not require a finiteness hypothesis; positivity and cancellation in this package are used only with finite groups.
- https://leanprover-community.github.io/mathlib4_docs/Mathlib/GroupTheory/QuotientGroup/Defs.html
  Confirms `QuotientGroup.mk'`, `QuotientGroup.mk'_surjective`, `QuotientGroup.eq_one_iff`, and the quotient map/kernel interfaces. Normality of every factor subgroup is proved and installed locally before group operations on the quotient are used.

The exact pinned Mathlib revision for the existing verifier is `0df444a360eaa60ab8c11dca51a86af692955474`; this agent has not run its compiler on these bytes. Current documentation can differ from that revision. All elaboration and actual axiom-report checks remain pending.

## Policy and assembly evidence

Only the existing adapter's pure lexical function was called, from `resume2-helper-request/adapter/verify.py`, SHA-256 `e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf`. No verifier code, schema, request, workflow, or runtime was changed. The source contains no admitted proof, custom axiom, executable elaborator directive, native computation bypass, or external import. The static policy check is not a kernel check.
