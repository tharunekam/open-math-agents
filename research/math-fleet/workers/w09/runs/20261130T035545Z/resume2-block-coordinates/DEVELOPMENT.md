# Uniform block-system coordinates and wreath embedding

## Concrete result and verification status

This component starts from an actual subgroup `D : Subgroup (Equiv.Perm α)`, an invariant equivalence relation `s : Setoid α`, a chosen point `x₀ : α`, and the explicit transitivity hypothesis

```lean
∀ x y : α, ∃ g : D, (g : Equiv.Perm α) x = y.
```

It constructs the quotient action, the image of one base-block stabilizer, a product-coordinate equivalence, and the local transporter components. Those components are then used to prove an injective homomorphism into the concrete wreath subgroup. Transitivity of both factors and of the full container is proved. For finite `α` and soluble `D`, solvability of both factors and the full wreath container is also derived.

The source does not assume a coordinate equivalence, an affine structure, the local transporter equations, faithful quotient or local actions of all of `D`, or solvability of the final wreath group.

The base file has 18 public theorems and 12 definitions. The self-contained bundle has 49 public theorems, 3 private supporting theorems, and 22 definitions: the frozen wreath body (26 public theorems), the base body (18), and five new composition theorems with one new homomorphism definition. Both bodies are copied exactly once, omitting only their first `import Mathlib` line; the bundle has a single `import Mathlib`.

**Status: a complete source candidate, with all proof bodies present and unchanged-adapter lexical policy checks passed. No Lean elaboration, kernel validation, or actual axiom audit has been performed for this component.** Independent review of this new component is requested separately. The copied wreath body has an independent ordinary mathematics and source review; that review is not a compiler result.

| File | SHA-256 | Bytes |
| --- | --- | ---: |
| `BlockSystemCoordinates.lean` | `7c924eca620ef7ca59dfa755c4991f91c89c20d4d0feadfa4060f9a343fd4358` | 12,783 |
| `BlockSystemWreathEmbedding.lean` | `80411b962998826215f272a96801f0e62c78fbf2440dce2eb57920b39e6eeb07` | 32,536 |
| Frozen wreath input | `291eb746fce100586830388f0313394fd85f80675b3f8112f4c6e8c6ca8c65d2` | 15,316 |

The current four-helper request remains unchanged and excludes this candidate. The 49-public-theorem bundle has no newly prepared verification request or guards; any future batch must deliberately choose a coverage plan consistent with the existing adapter limits.

## Exact assumptions and the two factors

Invariance is stated directly on the concrete permutation action:

```lean
hInv : ∀ (g : D) (x y : α),
  s.r x y → s.r ((g : Equiv.Perm α) x) ((g : Equiv.Perm α) y).
```

Since this quantifies over every element of the group, it also applies to inverses. No separate reverse-invariance assumption is needed. `block s x` is the quotient class of `x`, and `Fiber s b` is the actual subtype of points with class `b`.

The quotient permutation associated to `g` is constructed with the quotient map of `g` and the quotient map of `g⁻¹` as inverse. Quotient induction reduces the inverse and homomorphism laws to the concrete action laws. This gives

```lean
blockHom D s hInv : D →* Equiv.Perm (Quotient s)
quotientImage D s hInv := (blockHom D s hInv).range.
```

Write `B₀ = block s x₀` and `X = Fiber s B₀`. The base stabilizer is the actual subgroup of `D` fixing `B₀` under `blockHom`. Each such element restricts to a permutation of `X`; its inverse also stabilizes the block. Restriction gives `fiberHom`, whose range is the single local subgroup

```lean
baseImage D s hInv x₀ : Subgroup (Equiv.Perm X).
```

Thus `Q` is the quotient image and `P` is this base-fiber image. All local components below belong to this same `P`. The construction does not introduce separate independently chosen groups for different blocks.

The quotient action is transitive because representatives of any two blocks can be carried to one another by an element of `D`. The local image is transitive because an element carrying one point of the base fiber to another must stabilize their common quotient class. These arguments prove `quotientImage_transitive` and `baseImage_transitive` from the single original transitivity hypothesis.

Solvability is likewise a consequence: `Q` is an image of `D`, and `P` is an image of its base stabilizer. The latter is soluble by the injective subtype homomorphism into `D`. Neither argument uses transitivity or finiteness; the Lean section variables for those assumptions are omitted from these theorem interfaces when unused.

## Transporters and the constructed equivalence

Quotient transitivity supplies an actual group element `t_b : D` carrying `B₀` to every block `b`. `transporter` chooses such an element, and `transporter_spec` records

\[
\overline{t_b}(B_0)=b.
\]

There is no assumption that `t_{B₀}` is the identity. The later identities work for any choices satisfying this displayed property.

The forward coordinate map is

\[
e:X\times(\alpha/s)\longrightarrow\alpha,
\qquad e(x,b)=t_b(x).
\]

Its explicit inverse sends a point `a` to `(t_[a]⁻¹(a), [a])`. The first coordinate lies in `X`: applying the quotient permutation of `t_[a]` to its class gives `[a]`, and quotient-permutation injectivity identifies that class with `B₀`. This is proved in `transporter_inverse_mem`.

The two inverse laws then use the transporter property and the actual inverse identities of the permutations. They define a genuine equivalence

```lean
coordinates D s hInv x₀ htrans : (X × Quotient s) ≃ α.
```

With `[Finite α]`, the quotient and fibers are finite, and `degree_product` obtains the exact cardinal equation

\[
|X|\,|\alpha/s|=|\alpha|.
\]

This construction is more specific than an arbitrary equivalence based on equal cardinalities: its coordinate formula determines the local group action used below.

## Derivation of the common local components

For `g : D` and a block `b`, let `q = blockHom D s hInv g`. The actual group element

\[
k_{g,b}=t_{q(b)}^{-1}\,g\,t_b
\]

stabilizes `B₀`, since the successive quotient images are `b`, `q(b)`, and `B₀`. `localStabilizer` constructs this element as a member of the base stabilizer; no stabilizer-membership assumption is supplied by the caller.

The elementary group identity

\[
t_{q(b)} k_{g,b}=g t_b
\]

is proved as `localStabilizer_cocycle`. Here the theorem name refers to the displayed factor identity; no separate abstract cocycle structure is being asserted. Evaluating at a point `x` of the base fiber yields

\[
g(e(x,b))=e(p_{g,b}(x),q(b)),
\]

where `p_{g,b}` is the image of `k_{g,b}` under `fiberHom`, and therefore belongs to the one group `P`.

`uniform_transporter_equations` records the exact useful quantifier order:

```lean
∀ g : D, ∃ q : Q, ∀ b : Quotient s, ∃ p : P, ∀ x : X,
  (g : Equiv.Perm α) (e (x, b)) = e ((p : Equiv.Perm X) x, q b).
```

The quotient element depends on `g`, the local permutation may additionally depend on the input block `b`, and it is independent of the point `x`. The common factor `P` does not depend on `b`.

## Composition with the concrete wreath subgroup

The bundle includes the frozen `ConcreteWreathAction` implementation. Its action convention is input-block indexing:

\[
(p,q)(x,b)=(p_b(x),q(b)).
\]

The derived transporter equations therefore have exactly the orientation needed by its inclusion theorem. `BlockSystemWreathEmbedding.embedding` is the actual conjugated action `e⁻¹ g e`, corestricted to `wreath P Q` using those derived equations. The bundle proves:

- `embedding_injective`: equality in the target gives equality of the original concrete permutations.
- `embedding_intertwines`: `e (embedding g z) = g (e z)` for every point `z` of the product domain.
- `transported_group_le`: `D.map (coordinateHom e) ≤ wreath P Q`.
- `container_transitive`: the full container acts transitively, using the separately proved transitivity of `P` and `Q`.
- `container_isSolvable`: with `[Finite α] [Group.IsSolvable D]`, the full container is soluble.

The last result installs finiteness of the actual quotient and the proved soluble instances for `P` and `Q`, then invokes the frozen wreath extension proof. That proof embeds the top kernel into the finite function group `(Quotient s → P)` and derives finite-product solvability by induction. The conclusion is not an added assumption.

The coordinate embedding is faithful because the action is concrete and `e` is an equivalence. The quotient homomorphism and the base-stabilizer restriction can individually have kernels; no argument assumes otherwise.

## Finiteness, nonemptiness, and boundary cases

The quotient action, stabilizer restriction, transitivity implications, transporters, coordinates, and injective embedding work without finiteness. The basepoint `x₀ : α` supplies explicit nonemptiness. It also gives the actual point `⟨x₀,rfl⟩` of the base fiber and the quotient class `B₀`.

The final solvability composition uses `[Finite α]` to obtain a finite block set. This is stronger than the minimal hypothesis needed by the wreath theorem, which requires only finiteness of the block set, but it is the intended finite-degree application. The separate `P`/`Q` solvability results have no finite hypothesis.

The construction permits the equality relation and the universal relation. In the first case the fibers are singletons; in the second the quotient is a singleton. It also permits one-point `α`. An empty `α` is excluded by the explicitly supplied `x₀`, rather than by an implicit use of transitivity on an empty domain.

No theorem here says that the two factor degrees are at least two, that a factor is primitive, or that recursive degrees decrease. Those conclusions require the separate minimal nontrivial block-system construction.

## Provenance and checked scope

The sole project repository remains `tharunekam/open-math-agents`. No other project repository, private source, account, or workspace was accessed for this component, and this agent made no remote write.

The quotient, inverse, fiber, and soluble-image patterns were checked against the existing same-repository H3 source at:

- Commit `528f38f78a24a16b211dc1bb4b27fe3e1b376221`.
- Path `proofs/Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R2.H2.R1.H1.R1.H3.lean`.
- Git blob `e37b5d863aa95c31b54984c8e6b60349c2e40626`.
- Local exact-copy SHA-256 `c93eaba51600544589ef550a38e3b3638f8289cb2869dc216d0f30bfda0d8d31` at `resume2-affine/inputs/PrimitiveSolubleH3.lean`.

In particular that source uses the explicit local Setoid instance, `Quotient.map'`, `Quotient.inductionOn'`, `Quotient.fintype s`, actual quotient fibers, and `Group.isSolvable_of_surjective f.rangeRestrict_surjective`. The common transporter system, base image, equations, and final composition were developed here by elementary group reasoning. No novelty claim is made.

The injective-subgroup solvability invocation uses the signature supplied by the coordinator after consulting the public official documentation for the already-used Mathlib dependency:

[`Group.isSolvable_of_isSolvable_injective hinj`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/GroupTheory/Solvable.html#Group.isSolvable_of_isSolvable_injective).

The copied wreath body additionally uses the documented solvability-extension interface. Its independent reviewer also opened the permitted official documentation. These are current-documentation API checks, not pinned-runtime elaboration. This block-coordinate author performed no new remote source read for this component.

`SOURCE_CHECK.json` records the source and Git blob hashes, counts, exact-once copied-body assembly, and unchanged-adapter lexical policy results. The adapter snapshot SHA-256 is `e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf`.

The copied wreath independent review is `resume2-wreath-review/REVIEW.json`, SHA-256 `d974a8fbf39dae8e0ca4bf899f4b8f60acc40de1550e2e1dd7e70783866678cf`, with verdict `pass_ordinary_mathematics_and_source_review_only`. It does not independently review the new block-coordinate body or this composition.

## Remaining verification and integration work

Actual Lean elaboration must check quotient-instance inference, section-variable interfaces, reducibility of subgroup carrier/range witnesses, nested subtype coercions, dependent coordinate-inverse rewrites, and the use of `Nat.card_congr`/`Nat.card_prod`. The local-stabilizer proof also relies on monoid-hom map laws matching the permutation composition convention, and the final direct compositions rely on definitional agreement of the explicit derived equations with the frozen wreath interface. These are concrete elaboration points; no observed Lean diagnostic is being claimed.

The next structural step is to choose a suitable minimal nontrivial invariant equivalence relation and prove that this same base image `P` is primitive, with the strict degree inequalities needed for recursion. Iterated family construction, canonical finite relabelling, the final covering/counting theorem, and composition with the affine and quantitative estimates remain separate. This component does not claim a completed coarse-container theorem, H2 target, or accepted proof submission.
