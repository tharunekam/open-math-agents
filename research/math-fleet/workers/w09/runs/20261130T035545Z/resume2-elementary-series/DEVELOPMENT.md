# Elementary normal series with an exact dimension budget

## Status and scope

This frozen source candidate has passed independent mathematical and Lean source review by /root; compilation remains pending. It has not been compiled, kernel-checked, or supplied with actual axiom reports. The unchanged helper adapter's lexical source policy passed. No request, workflow, checker, prior frozen helper, remote branch, or other repository was modified.

The standalone source is `ElementaryNormalSeries.lean`, SHA-256 `323239183d7a315301f24a8db30919d58999d9ac18f44465d1c09351085d1869` (26,138 bytes). It contains 31 public theorem bodies: three exact dependency excerpts and 28 new bodies. There are 11 explicit definitions, one structure, and one inductive family. The selected dependency excerpts are taken from the reviewed sources in this same repository; this package does not copy the unrelated tuple-closure code from those larger bundles.

## Actual theorem delivered

For every finite soluble group G, the source constructs a finite G-normal chain from the trivial subgroup to G. Each step has an actual lower subgroup L and upper subgroup K, with L ≤ K. Its data include a prime p, a positive integer d, commutators of elements of K lying in L, pth powers of elements of K lying in L, and the proven equation

    Nat.card K = Nat.card L * p ^ d.

The new quotient-interpretation lemmas identify this data with the actual group K / (L.comap K.subtype). This quotient is proved commutative and p-torsion, has cardinality p^d, and its canonical ZMod p module has finrank exactly d. Thus the dimension is not an arbitrary numerical cost label.

The inductive chain indices carry the sum d of these dimensions and the product q of their prime-power orders. Theorems prove the exact product formula and the base-two budget:

    Nat.card K = Nat.card L * q
    2 ^ d ≤ q.

For the full chain, q is rewritten to Nat.card G. Consequently an actual dyadic order bound Nat.card G ≤ 2^b yields d ≤ b. The final corollary specializes b to m*(m+1), the order budget needed for the coarse affine argument. That corollary explicitly assumes the group-order bound; the existence of the normal series does not assume a series or a desired dimension conclusion.

## Construction and proof dependencies

`PrimitiveSolubleAction.exists_normal_elem_abelian` supplies an actual nontrivial G-normal elementary abelian subgroup N whenever G is nontrivial and finite soluble. Its theorem body is preserved exactly from `resume2-primitive/PrimitiveSolubleRegular.lean`; it uses the last nonzero term of the derived series and the p-torsion of that commutative term. Only this generic theorem is included, not the unrelated primitive-action statements in its source file.

The new prime-field construction repeats the explicit scalar formula c • x = c.val • x from the reviewed same-repository H3/affine source. It proves the module laws using reduction modulo p and p-torsion. `Module.card_eq_pow_finrank` then supplies the actual initial layer cardinal p^d. Nontriviality of N proves d ≥ 1.

The recursive existence proof is strong induction on Nat.card G. The trivial group uses the empty chain. In the other branch the induction hypothesis is applied to the actual quotient G/N. Quotient solubility is supplied by its surjective quotient homomorphism. The quotient order formula and |N| ≥ 2 prove strict decrease of the induction measure, including the case N = G. The quotient chain is pulled back along G → G/N; its lower endpoint is proved to be N and its upper endpoint is G. It is then concatenated with the actual elementary bottom layer.

Pullback is constructive at the level of all layer data. Normality follows by applying the homomorphism to conjugates, and commutator and power membership follow by homomorphism laws. To preserve the factor order, the proof restricts the surjective map to K.comap pi → K, proves this restricted map is surjective, and constructs an explicit equivalence between its kernel and pi.ker. The group-order quotient formula then proves

    card(K.comap pi) = card(K) * card(pi.ker).

This equation for both endpoints proves the pulled-back factor order. No additional factor-cardinality premise is introduced.

The actual quotient interpretation removes the inner subtype wrapper by an explicit equivalence between L.comap K.subtype and L. Cancelling the positive finite cardinal of L in the quotient-order formula identifies the actual factor order. Quotient surjectivity reduces commutativity and p-torsion to the layer membership proofs. Equality of canonical prime-field rank and stored rank follows from equality of powers of the same prime, with the elementary strict-growth argument written explicitly.

## Exact source assembly

Run `python resume2-elementary-series/assemble.py` from the run directory, or invoke the script by an absolute path. It resolves all paths relative to itself. It hash-checks the two prior dependency sources before extracting three complete theorem declarations. It preserves the new fragments verbatim, checks that every fragment and reused declaration occurs once, checks there is one Mathlib import, and calls only the unchanged adapter's lexical policy function. It does not launch Lean, dispatch a workflow, fetch a dependency, or alter the adapter.

The components, in order after the single import, are:

1. `ReviewedNormalInputs.inc`: the two exact transport normal-comap/top-comap declarations and the exact elementary-normal-subgroup theorem.
2. `ElementaryFactorSeries.inc`: explicit cardinality and module helpers, actual elementary layer data, pullback, and the finite chain with product/sum indices.
3. `ElementaryFactorInterpretation.inc`: the actual factor quotient, its cardinal/commutativity/power statements, and canonical module dimension equality.
4. `ElementarySeriesExistence.inc`: actual quotient induction and the full group-order/dimension-budget corollaries.

`ASSEMBLY_CHECKS.json` records the complete declaration inventory and exact hashes. Independent source review passed with no correction: `resume2-elementary-series-review/REVIEW.json`, SHA-256 `f8a6080bacc92a0b42de16fb957061e74426ca2c325ec76f1fca36b1d6c1a3f3`. The compilation gate remains pending. No earlier source-only review is treated as compiler evidence.

## Boundaries and remaining work

The construction proves the elementary-factor filtration and its total dimension budget. It does not assert that an arbitrary normal subgroup is ordinarily generated by its conjugation-operator generators. It does not yet produce the saving required for the large-orbit generating-tuple theorem.

The remaining concrete bridge is to carry these factors into the block-kernel filtration: use the actual intersections with powers of the normal terms, construct the factor embeddings into the corresponding induced modules, prove their equivariance, and apply a proved quantitative induced-module generator theorem to obtain actual tuples and their costs. The conjugation action on each prime-field factor can be made linear because it preserves multiplication and natural scalar multiplication; those action wrappers and the induced-module estimates are not included here.

Once those tuples exist, the separately reviewed augmentation and finite certificate machinery can turn them into ordinary generating tuples. Its algebraic transport and cost preservation have source-only reviews, and that is the precise level of evidence claimed here. The current file supplies no hypothesis that silently replaces the induced-module estimate.

The trivial finite group has d=0 and product 1. All constructed nonempty factors have positive d and prime p≥2. The finite quotient and subtype instances, local CommGroup and Module instances, dependent induction, and current pinned Mathlib elaboration remain genuine compiler obligations. No theorem about the full Erdős target is declared solved by this package.
