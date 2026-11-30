# Actual small/large orbit support split

## Frozen source and status

The extension `OrbitSupportSplit.inc` is frozen at SHA-256 `730b3f2ac6daae554bf1ff7bf9dfe34fcea412225cfa296c11ba59c1f8fb98e7` (21,141 bytes, 486 lines, 34 new public theorems). The standalone `OrbitSupportSplit.lean` is frozen at `fa8478a47e3fdafb8120adcb457bb9dce97fed7bb5d48a9ecd2be98142cfe185` (220,811 bytes). Both are source candidates awaiting independent review and compilation. No local Lean runtime, kernel validation, or actual axiom report was used.

The standalone source is below the existing verifier's 262,144-byte source cap. A future request selecting all 34 new theorems would need to respect the unchanged per-helper declaration limit; this package creates no request or guards.

## Inspected exact target and existing helpers

The exact H2 was read from `fleet-resume/target-reduction.lean`, the local copy of same-repository reduction blob `6794c43a04cce6cfdead924756ed42efa19fc949`. Its local hypothesis bounds the number of subgroups of a soluble permutation group on `Fin n` when all `MulAction.orbit` cardinalities are strictly less than a fixed threshold `C`. Its error function is only assumed monotone; no nonnegativity assumption is introduced here.

The exact frozen `KernelLiftCounting.lean` supplies faithful finite-family encoding, reconstruction from a first-factor kernel plus lifted generators, identity padding, and `card_product_subgroup_family_all_kernels`. Its SHA is `9e98d91b0311de3e3573fc33d8e0f74109069c2f9321257e79bfa64e14148974`.

The exact frozen `BoundedOrbitExponent.lean` supplies `count_of_kernel_lifts`. Its SHA is `13042841c7038cbb93e0c9095e00b519bd7ac0e0360092fda5a036ba40d0dbb9`. The relevant budget uses `32*k ≤ d₂` and `n=d₁+d₂` to absorb the tuple cost into the target square coefficient `1/16`.

## Actual support decomposition

Fix the actual labelled container `H = LabelledOrbitContainers.container n i`. Its orbit relation equals the partition `i.1` by the frozen labelled-family theorem. Define the degree of a point to be the cardinality of its actual partition fiber. For any natural threshold `C`, the source constructs:

- `SmallSupport i C`: points whose fiber has cardinality `< C`.
- `LargeSupport i C`: the complementary points, with proved fiber cardinality `≥ C`.
- An actual equivalence `Fin n ≃ SmallSupport i C ⊕ LargeSupport i C`.
- The exact identity `smallDegree i C + largeDegree i C = n`.

These supports are invariant under H because its permutations preserve the quotient class. The generic namespace `InvariantSupportSplit` constructs restriction homomorphisms, their actual permutation-image subgroups, soluble-image proofs, and a faithful joint restriction into the product of the two images.

The groups `smallImage i C` and `largeImage i C` are genuine subgroups of the permutation groups of the actual support subtypes. Both are soluble. Joint restriction embeds H into their direct product. Surjectivity of this embedding is unnecessary for the subgroup-count reduction and is not asserted.

The source does not merely infer bounds from point membership: it constructs equivalences between library orbit types before and after restriction and between an original orbit and its actual partition fiber. In particular:

```lean
smallImage_orbit_card :
  Nat.card (MulAction.orbit (smallImage i C) x) = blockDegree i.1 x.1

smallImage_orbits_lt :
  Nat.card (MulAction.orbit (smallImage i C) x) < C
```

## The subgroup orbit condition is retained

The local counted family is

```lean
{D : Subgroup H //
  OrbitContainerAssembly.orbitRelation (D.map H.subtype) = i.1}
```

The condition is called `Admissible`. Its split image is a subgroup of `smallImage i C × largeImage i C`. The actual second projection, mapped into the permutation group of `LargeSupport i C`, is proved equal to the original D restricted to that support. Therefore each of its orbit cardinalities equals the corresponding original block degree and is at least C.

An arbitrary subgroup of the large container can have smaller orbits. No theorem here assigns the large-orbit condition to arbitrary subgroups. The intermediate predicate `ProductAdmissible` requires an actual split-image witness from an admissible subgroup. The generating-tuple premise is used only after the corresponding large-orbit property has been derived.

The explicit equivalence `ambientSameOrbitEquiv` identifies this family with

```lean
{D : Subgroup (Equiv.Perm (Fin n)) //
  D ≤ H ∧
  OrbitContainerAssembly.orbitRelation D =
    OrbitContainerAssembly.orbitRelation H}
```

This is the exact subtype requested by the independently authored global aggregation. The forward direction takes a comap to H; the inverse maps back through H's subtype homomorphism. Both inverse identities are proved using explicit subgroup-membership witnesses.

## Conditional kernel-lift and exponent reduction

The new `card_admissible_of_short_large_generators` proves

\[
|\{D\le H:\operatorname{Orb}(D)=\operatorname{Orb}(H)\}|
\le |\operatorname{Sub}(A)|\,(|A|\,|B|)^k,
\]

where A and B are the actual small and large support images. Its explicit generation input is:

```lean
∀ J : Subgroup B,
  (∀ x : LargeSupport i C,
    C ≤ Nat.card (MulAction.orbit (J.map B.subtype) x)) →
  ∃ j : ℕ, j ≤ k ∧ ∃ y : Fin j → B,
    Subgroup.closure (Set.range y) = J
```

Every J is soluble because B is soluble; `largeSubgroup_isSolvable` supplies this fact. The premise is a genuine unresolved generating-tuple input. It is a parameter of a conditional theorem, with no added axiom and no assertion that the deep large-orbit theorem has been proved.

The proof first injects admissible subgroups into their faithful split images, then uses the existing first-kernel-plus-lifts encoding. Short tuples are padded with identities. The kernel ranges over all subgroups of the small image, exactly matching the bounded-orbit subgroup-count input.

The final theorem `count_ambient_same_orbit_of_short_large_generators` has the exact ambient-family conclusion

\[
|\mathrm{SameOrbitSubgroups}(H)|
\le 2^{n^2/16+g(n)}.
\]

It takes the displayed generation premise, `32*k ≤ largeDegree`, monotonicity of g, the small-image subgroup-count estimate, and the product-order estimate `|A||B| ≤ 2^(2n)`. The proved support degree sum and frozen exponent lemma supply the remainder of the argument.

The small and large images currently act on support subtypes. Transporting the exact H2 `Fin d₁` hypothesis and the known order theorem through fixed labels remains an explicit integration interface. Those estimates are not replaced with assumed final per-container or global counts. Global finite-union counting, factorial/logarithm overhead, and the degree-zero global target are owned by the separate aggregation source.

## Degenerate supports and threshold cases

No support nonemptiness or threshold positivity is assumed. Empty support restriction images are the actual trivial permutation images; the finite-support cardinal identity still holds. If a support is empty, its pointwise orbit conditions are vacuous. The final estimate remains conditional on its displayed tuple and counting premises. In particular, no positive value of `g 0` is silently assumed.

## Provenance and validation limits

All project sources accessed belong to the sole authorized `tharunekam/open-math-agents` work. No other project repository, private source, or external service was read for this task. The generic invariant-support restriction and pair-injectivity constructions follow the same-repository H3 proof's explicit patterns at local `resume2-affine/inputs/PrimitiveSolubleH3.lean`, blob `e37b5d863aa95c31b54984c8e6b60349c2e40626`. The new orbit equivalences, support threshold construction, admissible-family bridge, and conditional composition are original work in this session.

The complete bundle includes the frozen labelled-family source `7eacdf8c…`, the kernel-lift source, and the exponent source exactly once, with one `import Mathlib`. `INPUTS.json` records exact hashes and normalized body identities. `SOURCE_CHECK.json` records the unchanged adapter's lexical policy and byte-cap checks. A fragment policy check adds only an `import Mathlib` prefix. A delimiter balance check caught and corrected one parenthesis before source freeze; it is not a Lean parser or compilation test.

Independent source review should check inherited section parameters, concrete permutation-action reduction in `MulAction.orbit`, nested map-membership witnesses, support equivalence inverse proofs, the faithful subgroup-map injection, and the exact real/natural coercions in the last exponent call. All imported API resolution and kernel checking remain pending. Frozen prior source files and both existing helper requests were not edited.
