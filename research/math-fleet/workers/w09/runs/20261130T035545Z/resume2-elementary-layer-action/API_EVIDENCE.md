# API and same-repository provenance

## Same-repository proof inputs

The exact base is `resume2-elementary-series/ElementaryNormalSeries.lean`, SHA-256 `323239183d7a315301f24a8db30919d58999d9ac18f44465d1c09351085d1869`. No base byte is edited. Its independent source/math review is `resume2-elementary-series-review/REVIEW.json`, SHA-256 `f8a6080bacc92a0b42de16fb957061e74426ca2c325ec76f1fca36b1d6c1a3f3`; the review explicitly leaves compilation pending.

The existing same-repository `resume2-affine/TranslationNormalizerAffine.lean` supplied the source pattern for building LinearEquiv values from additive equivalences, using `f.map_nsmul c.val x`, and proving solubility of an actual range with `Group.isSolvable_of_surjective ...rangeRestrict_surjective`. This extension supplies new quotient maps, inverse laws, ambient homomorphism laws, and explicit canonical module bindings; those new bodies require their own independent review.

## Official Mathlib documentation

The current documentation page inspected is:

https://leanprover-community.github.io/mathlib4_docs/Mathlib/GroupTheory/QuotientGroup/Defs.html

The definitions used are `QuotientGroup.map N M f h`, with h proving preservation of the lower subgroup, `QuotientGroup.map_mk'` for its value on a quotient representative, and `QuotientGroup.mk'_surjective` for reduction to representatives. The lower preservation proof is new and explicit in the source. The actual normal quotient group structure is installed from the stored layer normality before these APIs are used.

These are current official documentation observations, not an observed compiler result at the existing verifier's pinned Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. No linked GitHub source, other project checkout, proprietary source, or unrelated workspace was read for this extension.

## Static verification only

The unchanged adapter `resume2-helper-request/adapter/verify.py`, SHA-256 `e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf`, was imported only to call its lexical source-policy check. No admitted proof, new axiom, executable elaborator directive, runtime bypass, or extra import is introduced. `ASSEMBLY_CHECKS.json` records the exact byte binding. Actual compiler and axiom-report evidence remain absent.
