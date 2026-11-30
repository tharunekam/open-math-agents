# Independent review of the primitive soluble affine extraction

Reviewer: `/root`. Author: `/root/counting_formalization`.

## Verdict

Pass for ordinary mathematics and source review after restoring the original
source's scoped notation and classical-instance context. This is not a compiler
result, kernel check, or complete coarse-container theorem.

The reviewed standalone source is `PrimitiveSolubleRegular.lean`, SHA-256
`7a0fef8590b57e91ddf096ccdb246db5feff654360ccf43d93fd09ec87bb4604`.
The reviewed composition bundle is `PrimitiveSolubleAffine.lean`, SHA-256
`d81532194c8499f4b465180db840a9d2c404ba6564c1dec43db0a66ad2045205`.
The bundle retains the previously independently reviewed affine source at
`5cca41d5871d5747b736d88c438ba663fe787b06e56a03b13c33b308c1787bc4`.

## Correction found and applied

The first extraction preserved the normal elementary-abelian lemma body but
omitted the original H3 header's `open scoped Classical commutatorElement`.
The copied body uses group-commutator notation and classical choices/decisions.
I required that context to be restored before accepting the extraction. The
author restored the scope inside the primitive namespace in both the standalone
file and the bundle. The initial hashes `f946ca3b...` and `0e56908b...` are
superseded. This was a source dependency correction; no compiler failure was
observed or simulated.

I compared the complete original H3 lemma with the new public lemma. Apart from
replacing `private lemma` by `theorem`, its body and statement are exact. The H3
input is the selected repository's blob
`e37b5d863aa95c31b54984c8e6b60349c2e40626`, SHA-256
`c93eaba51600544589ef550a38e3b3638f8289cb2869dc216d0f30bfda0d8d31`.
The source scopes are checked separately from the proof-body comparison.

## Mathematical checks

The explicit `IsPrimitive` predicate includes transitivity and says that any
invariant equivalence relation containing distinct related points is universal.
For a concrete subgroup of permutations, faithfulness comes from its underlying
permutation representation. This predicate is sufficient for every argument in
the candidate. No equivalence with a different library primitivity predicate is
claimed.

The normal elementary-abelian construction chooses the last nontrivial term of
the derived series, proves it abelian, selects a prime-order element, and takes
the subgroup of elements killed by that prime. Conjugation preserves this
subgroup; commutativity makes it closed under multiplication. The prime-order
element proves it is nontrivial. The construction has finite-group, solvability,
and nontriviality hypotheses explicitly present.

For a normal subgroup N, the orbit relation is an equivalence relation. Invariance
is proved using conjugation in the correct direction. If N is nontrivial, one of
its underlying permutations moves a point. That supplies distinct related points.
The primitive-action premise therefore makes the relation universal, which is
the required transitivity of N. The argument does not infer normal-subgroup
transitivity merely from transitivity of the ambient group.

The separate transitivity lemma makes the ambient group nontrivial by choosing
two distinct points and an element taking one to the other. The extracted
existence theorem then derives N from the action hypotheses, rather than
assuming N or assuming the desired affine representation.

The final bundle composes the derived N with the already reviewed regular-normal
coordinate theorem. Its additive and module structures preserve the original
subgroup operations. The resulting coordinate map is a genuine equivalence; the
joint translation/linear parameter map is injective, and the linear image is
soluble. There is no unsupported claim that the linear map alone is faithful.

The degree formula follows from the cardinality of the coordinate equivalence
and `Module.card_eq_pow_finrank`, following the same pattern already in H3.
The positive dimension follows from the explicit nontrivial finite point set:
dimension zero would give cardinality one. Thus the finite nontrivial primitive
action has prime-power degree p^d with d at least one.

## Boundaries and next work

The candidate does not yet identify its vector space with a fixed standard
vector space for each degree. It also does not construct the full affine
overgroup attached to every soluble linear subgroup, prove the required wreath
container recursion, count the labelled orbit-family cover, or supply the
large-orbit generator theorem. These remain explicit obligations.

All reviewed implementation inputs for this extraction are original reasoning,
the selected repository's pinned H3 proof, and the previously reviewed affine
candidate. The separate public dependency-documentation lookup used for the
forthcoming solvability wrappers is not part of this extraction's proof-body
provenance. No other project repository, private input, external message, or
runtime installation was used in this review.

Actual Lean elaboration must still check the exact imports/scopes, inferred
instances, copied API names, and module-structure reductions. Actual axiom
reports remain required under the unchanged existing policy. The current frozen
56-pair request was not modified by this work.
