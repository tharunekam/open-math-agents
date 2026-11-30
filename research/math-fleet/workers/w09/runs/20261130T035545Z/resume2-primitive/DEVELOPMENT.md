# Primitive soluble permutation groups: structural extraction and affine composition

## Deliverables and status

This package removes the assumed normal elementary abelian subgroup from the earlier affine helper. The standalone structural source derives that subgroup from a finite, nontrivial, primitive, soluble permutation action. The separate standalone bundle composes the new result with the unchanged affine helper and also proves that the action degree is a positive prime power.

| File | Exact frozen SHA256 | Scope |
| --- | --- | --- |
| `PrimitiveSolubleRegular.lean` | `7a0fef8590b57e91ddf096ccdb246db5feff654360ccf43d93fd09ec87bb4604` | 4 public theorems and 2 explicit action definitions; 7,207 bytes, 173 lines. |
| `PrimitiveSolubleAffine.lean` | `d81532194c8499f4b465180db840a9d2c404ba6564c1dec43db0a66ad2045205` | The exact earlier affine body, the exact new structural body, and one composition theorem; 25,968 bytes, 654 lines. |

Both files have complete proof bodies. Neither has been elaborated, compiled, kernel-checked, or subjected to an actual Lean axiom audit. There are no placeholders, extra axioms, native proof bypasses, or `OMA.solution` declaration. `SOURCE_CHECK.json` records lexical checks and exact component inclusion. An independent reviewer must still assess the frozen source, and the existing helper-verifier route must establish compilation and actual axioms.

No frozen affine or earlier counting source, current verifier request, official checker, or external application was changed. All new development is in `resume2-primitive`. The earlier affine package's manifest was separately updated to bind its completed independent source review; its Lean bytes remain unchanged.

## Exact hypotheses: an actual primitive permutation action

The source works with `D : Subgroup (Equiv.Perm α)`. Faithfulness is inherent in this concrete permutation subgroup; it is used when a nonidentity subgroup element must move some point.

`IsTransitive D` means that for every `x y : α`, some `g : D` sends `x` to `y`.

`IsPrimitive D` is the conjunction of this transitivity condition and the following explicit invariant-equivalence-relation condition: for every `s : Setoid α` invariant under every element of `D`, if two distinct points are related by `s`, then every pair of points is related by `s`. Thus invariant equivalence relations are diagonal or universal. This is the exact form of primitivity used in the pinned H3 proof. The source does not claim an unproved identification with a separately named Mathlib action predicate.

The combined structural theorem assumes `[Fintype α]`, `[Nontrivial α]`, `[Group.IsSolvable D]`, and `IsPrimitive D`. Its conclusion constructs a prime `p` and `N : Subgroup D` with:

- normality and `N ≠ ⊥`;
- commutativity of `N`;
- `a ^ p = 1` for every `a : N`;
- transitivity of `N` on the whole set `α`.

No normal subgroup, regular coordinate parameterization, affine action, linear representation, or prime-power degree is assumed as a hypothesis.

## Public structural theorems

`exists_normal_elem_abelian` is a public extraction of the existing H3 private lemma. It applies to any finite nontrivial soluble group. Its full proof body is copied exactly, changing only the declaration from `private lemma` to public `theorem` and its enclosing namespace.

`nontrivial_of_transitive` shows that a transitive permutation group on a nontrivial set is nontrivial.

`normal_subgroup_transitive` proves that every nontrivial normal subgroup of a primitive concrete permutation group is transitive. This theorem does not require finiteness or solubility.

`exists_normal_elem_abelian_transitive` combines the first three results under the finite primitive soluble hypotheses. It produces all the structural inputs needed by the frozen affine helper.

## Ordinary mathematical proof

### A normal elementary abelian subgroup

For a nontrivial finite soluble group `G`, let `m` be the least derived-series index whose term is trivial. Nontriviality gives `m > 0`. Set `A = G^(m-1)`. This subgroup is normal, nontrivial, and abelian, because its next derived term is trivial.

Choose a prime divisor `p` of `|A|`. By Cauchy's theorem, `A` has an element of order `p`. Let

\[
N=\{a\in A:a^p=1\}.
\]

Because `A` is abelian, this is a subgroup. Conjugation preserves both membership in `A` and the equation `a^p=1`, so it is normal in `G`. The element of order `p` makes it nontrivial. It is commutative and has exponent dividing `p`, hence is elementary abelian after the explicit prime-field module construction in the affine helper.

The copied proof establishes each of these assertions. It does not assume a minimal normal subgroup or invoke the desired affine classification.

### A normal subgroup's orbits

For nontrivial normal `N ≤ D`, define a relation by `x ~ y` exactly when an element of `N` sends `x` to `y`. The code proves reflexivity, symmetry, and transitivity directly; the transitivity witness is the correctly ordered product `g₂ * g₁`.

Normality makes this equivalence relation invariant under `D`: the witness transporting `g x` to `g y` is `g*a*g⁻¹` when `a` transports `x` to `y`. The proof checks that conjugation direction by evaluating the action and cancelling `g⁻¹g`.

Since `N` is nontrivial and is represented faithfully by actual permutations, some element of `N` moves some point. The orbit equivalence relation therefore contains two distinct related points. Primitivity forces it to be universal. That is exactly transitivity of `N`.

Combining this with the elementary abelian construction gives the required `N`. A transitive abelian subgroup of a faithful permutation group is regular; that final orbit-map bijectivity is proved in the unchanged affine helper rather than added as a premise here.

## Affine composition and positive degree exponent

The bundle's new theorem is

```lean
PrimitiveSolubleAction.exists_primitive_soluble_affine_coordinates
```

It assumes the same finite, nontrivial, primitive, soluble action and an arbitrary chosen point `x₀ : α`. The point is a coordinate choice, not an additional restriction on the action.

The theorem constructs `p`, its primality witness, `N`, its commutativity and exponent proofs, the explicit `ZMod p` module on `Additive N`, an equivalence `e : Additive N ≃ α`, and a group homomorphism

```lean
L : D →* (Additive N ≃ₗ[ZMod p] Additive N).
```

It proves normality and nontriviality of `N`, `e 0 = x₀`, positive dimension

```lean
1 ≤ Module.finrank (ZMod p) (Additive N),
```

and the exact degree identity

```lean
Fintype.card α = p ^ Module.finrank (ZMod p) (Additive N).
```

It also proves that `L.range` is soluble, the combined translation/linear parameter map is injective, and

```lean
e.symm ((g : Equiv.Perm α) (e x)) =
  e.symm ((g : Equiv.Perm α) x₀) + L g x
```

for every `g` and `x`. The linear map `L` alone need not be injective; faithfulness belongs to the pair of translation vector and linear part.

For the cardinality identity, the equivalence `e` identifies the underlying finite set with the prime-field module. The same `Module.card_eq_pow_finrank` and `ZMod.card` interface used in H3 gives `|α| = p^d`. If `d=0`, this would give `|α|=1`, contradicting the explicit nontriviality assumption. Thus `d≥1`.

The singleton and empty actions are excluded by `[Nontrivial α]`, as required for a primitive factor of degree at least two. The separate degree-one coarse-container case remains the empty chain; the theorem does not silently assert positive dimension for it.

## Exact provenance and assembly

All original mathematical proof material comes from the sole authorized repository, `tharunekam/open-math-agents`:

- Pinned commit: `528f38f78a24a16b211dc1bb4b27fe3e1b376221`.
- Path: `proofs/Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R2.H2.R1.H1.R1.H3.lean`.
- Git blob: `e37b5d863aa95c31b54984c8e6b60349c2e40626`.
- Local exact source: `inputs/PrimitiveSolubleH3.lean`, SHA256 `c93eaba51600544589ef550a38e3b3638f8289cb2869dc216d0f30bfda0d8d31`.

The normal elementary abelian proof is copied from source lines 98–163 with only its visibility/declaration keyword changed. The original `open scoped Classical commutatorElement` command from H3 line 10 is also preserved before that proof. Root independently caught its omission in the first extraction: the commutator notation and the classical decidability used by `Nat.find` depend on that header context. The source and bundle were corrected before the current freeze. Exact proof-body copying alone was not treated as proof that all header dependencies had been retained; no compiler failure was claimed. The action nontriviality argument adapts lines 336–342. The normal-orbit argument adapts lines 346–388. The prime-power degree calculation reuses the source API patterns from lines 446–457. No external repository, paper, or website was consulted.

The affine component is the exact frozen sibling source `../resume2-affine/TranslationNormalizerAffine.lean`, SHA256 `5cca41d5871d5747b736d88c438ba663fe787b06e56a03b13c33b308c1787bc4`. Its independent source review is `../resume2-affine-review/REVIEW.json`, SHA256 `0285e50017fc62fdb35ae2a4a7a3bb6037f511f38637dda0a4267cccb56f8841`; that review makes no compiler claim.

`build_bundle.py` checks both component hashes, removes only their initial shared `import Mathlib` lines, and inserts the remaining bodies exactly once into the standalone bundle before the new composition theorem. It runs no Lean command, network operation, or external write. Its paths are based on `__file__`, so the sibling layout is portable. `SOURCE_CHECK.json` independently confirms the exact component inclusion and the unchanged copied normal-subgroup proof.

## Remaining interfaces and verification risks

The previously assumed elementary abelian/transitive subgroup input is now derived in this source bundle. The remaining structural work toward the finite coarse-container theorem is the fixed-basis relabelling to a common vector space `(Fin d → ZMod p)`, the affine-container subgroup wrapper and its solubility/transitivity, and the imprimitive block/wreath recursion and counting assembly. Other workers own the container and wreath developments. None of those conclusions is claimed here.

For Lean verification, the new risks are the automatically inferred finite subgroup and finite-module instances, projections from the explicit primitivity definition, the dependent existential/`letI` packaging in the composition theorem, and `Module.card_eq_pow_finrank` under the constructed module. The inherited affine constructor, scalar-inference, and definitional-coordinate checks remain the ones already recorded in its independent review. These are unverified elaboration points, not demonstrated failures.

The next gate is an independent exact-byte source review, then the existing unmodified helper-verifier with explicit type guards and actual axiom reports. Until those checks run, this is a complete source candidate and an ordinary mathematical derivation, not a Lean acceptance result or a proof of the full H2 target.
