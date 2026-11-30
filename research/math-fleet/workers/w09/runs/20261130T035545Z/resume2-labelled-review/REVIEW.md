# Independent review: labelled partitions and fiber permutations

## Verdict and exact source

**Pass ordinary mathematics and Lean source review after one explicit simplifier clarification.** All ten theorem bodies and three definitions were read. No mathematical gap or further concrete source correction was identified. This is not a compiler, kernel, or actual axiom-report result.

- Source: `resume2-counting/LabelledPartitionCount.lean`.
- Reviewed SHA-256: `23fe60aef00f829c01d5b495ce550e08f495e70aeced28cd595e0db1323db2c4`.
- Git blob: `1720ed280aef87a462a87f8b0627ef734d831260`.
- Size: 4,266 bytes.
- Reviewer: `/root/live_proof_review`, independent of the author `/root`.

## Source-level clarification history

The initial candidate had SHA-256 `a3ec76cf81f9fa247f43aea421d5d661fb070464829cc94df91854b9efda41ae` and size 4,248 bytes. In the same-index dependent-pair injectivity step, the reviewer suggested explicitly including the simplifier rule for the reflexive index equality `i = i`:

```lean
simpa only [Sigma.mk.inj_iff, eq_self_iff_true, heq_eq_eq, true_and] using h
```

The author added `eq_self_iff_true` to that list. This makes the intended reduction of the common index component explicit before eliminating the conjunction. It is a source-level clarification, not an observed compiler failure or a change to the mathematics.

Removing exactly the added `eq_self_iff_true, ` bytes reproduces the initial hash. No other source byte changed. The final review applies only to the corrected hash above.

## Quotient representatives and partition coding

### Existence and the representative specification

`exists_quotient_representative` proves that every element of `Quotient r` has a representative by quotient induction. It requires no inhabited underlying type. If the underlying type is empty, its quotient is empty, so there is no quotient element requiring a choice.

The noncomputable `representative` definition chooses one witness of this proved existence statement. `representative_spec` states exactly that mapping the chosen representative back into the quotient gives the original class. There is no unproved choice of representatives or additional axiom declaration in the file; the ordinary classical choice principle supplies the definition.

### Recover the relation from the code

`partitionCode r x` selects the representative of the class of `x`. The theorem `partitionCode_eq_iff` proves

`partitionCode r x = partitionCode r y ↔ r.r x y`.

For the forward direction, equality of the selected values gives equality of their quotient classes, and the representative specification identifies these classes with the original classes of `x` and `y`. `Quotient.exact` recovers the relation. For the reverse direction, `Quotient.sound` identifies the original classes, and applying the representative function gives equal selected values.

The chosen representative need not be a least element or otherwise canonical in an order. The proof needs only one fixed well-defined representative per quotient class and its specification. Arbitrary representative choices cannot create a collision between unrelated classes.

### Injectivity of the relation-to-code map

`partitionCode_injective` compares two setoids whose code functions are equal. For every pair `x,y`, the relation recovery theorem translates each relation proposition to equality of code values. Rewriting by the function equality makes those propositions equivalent. Setoid extensionality therefore identifies the relations, including their proof fields by proof irrelevance.

The direction is correct: the code determines the equivalence relation. It is not asserted that every function is a partition code. Counting all functions supplies a valid larger finite set.

### Finiteness and the cardinal estimate

`finite_setoids` derives finiteness of the setoid type from this injection into the finite function space `α → α`. `card_setoids_le` then proves

`Nat.card (Setoid α) ≤ (Nat.card α)^(Nat.card α)`.

`card_partitions_fin_le` specializes to `Fin n`, obtaining the exact labelled-partition bound `n^n`. The elements counted are equivalence relations on the fixed labelled set, not partitions modulo relabelling or presentations with repeated choices.

For an empty underlying type, there is one function from the type to itself and one equivalence relation. At `n = 0`, the right side is the natural-number power `0^0 = 1`. The source therefore includes this boundary without a positive-degree or inhabitance hypothesis.

## Independent permutations of dependent fibers

### The permutation construction

`fiberPermutation p` maps a dependent pair `(i,x)` to `(i,p i x)`. Its inverse uses the inverse permutation in the same fiber. The index is unchanged in both directions, so each result has the correct dependent fiber type. The two inverse proofs reduce to the ordinary inverse identities of `p i`.

This construction is valid for arbitrary index and fiber types and arbitrary separate universes. Its definition requires no finiteness or inhabitance. Empty index types and empty fibers are handled by the corresponding empty functions and unique empty-fiber permutations.

### Injectivity

If two constructed permutations are equal, evaluating them at `(i,x)` gives

`Sigma.mk i (p i x) = Sigma.mk i (q i x)`.

The index is the same on both sides. Constructor injectivity yields the reflexive index equality and heterogeneous equality of the second components; the added simplifier rule discharges the former, and the latter becomes ordinary equality because the fiber types are identical. Function and equivalence extensionality then recover equality of the entire permutation families.

No dependent transport or choice of a block ordering is omitted mathematically. Permutations that differ in any actual fiber element produce different permutations of the sum. Empty fibers contain no distinguishing element and have only the identity permutation, which is consistent with the same proof.

### Cardinality and factorial conversion

Under a finite index type and finite fibers, the dependent sum and its permutation type are finite. The injection gives

`Nat.card (∀ i, Equiv.Perm (β i)) ≤ Nat.card (Equiv.Perm (Sigma β))`.

The last theorem chooses a finite enumeration of the sum and uses the standard permutation-cardinality identity to obtain

`Nat.card (∀ i, Equiv.Perm (β i)) ≤ Nat.factorial (Nat.card (Sigma β))`.

Its formal left side is the cardinality of the dependent type of independent fiber permutations. This is the finite-family interface representing the product of block-factorial counts; the file does not separately rewrite it to explicit finite-product notation.

If the index type is empty, or if all fibers are empty, the sum is empty. Both the family of fiber permutations and the full permutation type then have one element, and the factorial bound is `1 ≤ 0! = 1`. Mixing empty and nonempty fibers introduces no artificial permutation choices for the empty ones.

## Lean/API assessment

The quotient existence proof, chosen witness specification, and relation recovery have coherent types and equality orientations. The two `partitionCode` definitions are reducible noncomputable definitions, so their appearances in the quotient calculation are definitionally the same as the representative expressions used in the supporting theorem.

The `Setoid.ext` proof expresses the correct pointwise equivalence of relation propositions. The dependent-pair proof now states the intended simplification of a same-head Sigma equality explicitly. The last cardinality conversion only needs a `Fintype` instance for the dependent sum and its permutation type; the unchanged left side can remain a natural cardinality throughout the simplification.

The existing same-repository H3 proof at commit `528f38f78a24a16b211dc1bb4b27fe3e1b376221`, Git blob `e37b5d863aa95c31b54984c8e6b60349c2e40626`, exhibits the `Nat.card_eq_fintype_card` and `Fintype.card_perm` conversion pattern. The target reduction and prior helpers exhibit finite-function cardinalities and injection-based bounds. These source observations are not fresh compiler evidence for this candidate.

A bounded search of the sole repository for `Setoid.ext` and `Sigma.mk.inj_iff` returned no indexed examples. This was not treated as evidence of API absence. The exact `Setoid.ext` interface, Sigma constructor-injectivity simplification, and remaining instance inference remain compiler obligations.

Other unverified elaboration points are quotient induction and implicit arguments, reducible representative-code expressions, `Finite` instances for function spaces and dependent sums, inverse simplification in the constructed equivalence, and the factorial conversion under local `Fintype` instances. No additional source edit is justified from the available evidence.

## Static policy and preserved scope

The corrected source passes the pure lexical policy of the unchanged existing helper adapter, SHA-256 `e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf`. It imports only Mathlib, contains no placeholder proof or new axiom declaration, and introduces no catalogue target.

The current four-helper request and its final manifest remain at hashes `4ac503295b4aa3c91bc66b24b78b1046ff3cb69acd6f55a161ae50a0b6e43999` and `9e6ef12c2ad470130e2cc6497517df576e80a8b99a5cabf1cc434a95cf4f677f`. This new candidate is not part of that request. No earlier source, guard, packet, workflow, runtime, or external application was changed by the reviewer.

The next verification step is a future exact-hash compilation with independently reviewed full-type guards and actual axiom reports. This file does not construct orbit containers, prove their covering property, or establish the full H2 target.
