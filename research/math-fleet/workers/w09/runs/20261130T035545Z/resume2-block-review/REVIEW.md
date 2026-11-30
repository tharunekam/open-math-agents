# Independent review: block coordinates and wreath embedding

## Verdict and identities

**Pass for ordinary mathematics and Lean source review. No source correction is requested.** The review reads all 18 new block-coordinate theorem bodies, the five composition theorems, and the preserved concrete wreath implementation. The full bundle has 49 public theorems, three private supporting theorems, and 22 definitions. No Lean compilation, kernel acceptance, or actual axiom-report check was performed.

| Candidate | SHA-256 | Git blob | Bytes |
|---|---|---|---:|
| `BlockSystemCoordinates.lean` | `7c924eca620ef7ca59dfa755c4991f91c89c20d4d0feadfa4060f9a343fd4358` | `b27727535b9c7354d5f3ac3bbb730d78e5ffdf18` | 12,783 |
| `BlockSystemWreathEmbedding.lean` | `80411b962998826215f272a96801f0e62c78fbf2440dce2eb57920b39e6eeb07` | `7a10714d80d9a4e95ae3188c66be43204eecf116` | 32,536 |
| `COMPOSITION.lean.txt` | `f25a9ba286660f3915dfdd14b5b3e62cd0e4c6c331e938480d0a803a7f82114e` | `0f925f0d257796463f3cb474826bbd7ed1e575d0` | 4,258 |
| Preserved `ConcreteWreathAction.lean` | `291eb746fce100586830388f0313394fd85f80675b3f8112f4c6e8c6ca8c65d2` | `bd57ee6d5e7b3a13feaaa77069922e4758f89bb3` | 15,316 |

The new block files are under `resume2-block-coordinates`; the preserved wreath source is under `resume2-wreath`. No new block-source commit was supplied, so the review binds exact local byte identities without asserting a remote source ref. The author is `/root/repository_scope_audit`, and the independent reviewer is `/root/live_proof_review`.

## Quotient action and the base fiber

The input is a concrete permutation subgroup D, an equivalence relation s invariant under every element of D, a base point, and transitivity when coordinates are needed. The invariance hypothesis also applies to inverse elements because they belong to D. Thus the quotient maps induced by g and its inverse are well defined and mutually inverse. The source proves their inverse identities on representatives, reducing to ordinary inverse identities in D. The quotient homomorphism's identity and multiplication laws likewise reduce to representative computations. The quotient image Q is the actual range of this homomorphism.

The base stabilizer is the actual subgroup of D fixing the block of the base point. Closure under multiplication follows from composition of quotient permutations. The inverse proof applies the inverse quotient permutation to the fixed-block equality; its final symmetry has the correct direction.

An element of the base stabilizer preserves the whole base fiber, not merely its base point. The source proves this by applying the quotient homomorphism to the fiber's defining equality. The inverse element lies in the same stabilizer, so restriction gives an actual permutation of the fiber. This restriction respects multiplication. Its range P is therefore an actual subgroup of permutations of one fixed base fiber.

Transitivity of Q follows by choosing representatives of two quotient blocks and using transitivity of D on those representatives. Transitivity of P follows by taking two points of the base fiber and choosing g in D mapping the first to the second. Because both lie in the same base block, the quotient action of g fixes that block, so g belongs to the base stabilizer and its restriction gives the required element of P.

These arguments require no assumption that the block system is proper or that either factor has degree at least two.

## Transporters, inverse coordinates, and one common local factor

For every block b, the construction chooses an actual element t_b of D taking the base block to b. The coordinate map sends `(x,b)` to `t_b(x)`, where x belongs to the fixed base fiber.

The proof that `t_b` maps that fiber into b uses the fiber equality and the chosen transporter's quotient-action specification. For the inverse direction, applying the quotient permutation induced by `t_b` to the desired fiber equality reduces it to the original block-membership hypothesis. Injectivity of that quotient permutation supplies the conclusion. The inverse coordinate map therefore takes a point a to the pair consisting of `t_[a]⁻¹(a)` and its actual block `[a]`.

The left inverse proof identifies the transported block with b, after which the same chosen transporter appears in both directions. Subtype extensionality removes the fiber-membership proof fields. The right inverse is the ordinary permutation inverse law. The choices need not satisfy `t_base = 1`; no such normalization is assumed or needed.

For g in D and block b, put `u = t_(g·b)` and `t = t_b`. The local element is

```text
u⁻¹ * g * t.
```

Its quotient action fixes the base block: t takes the base block to b, g takes b to g·b, and u inverse returns g·b to the base block. The source proves exactly this using the quotient homomorphism and the two transporter specifications.

This element belongs to the one base stabilizer, so restricting it gives an element of the same P for every b. The associated identity

```text
t_(g·b) * local(g,b) = g * t_b
```

has the correct orientation for the transporter equation. Evaluating it at the base-fiber point and taking symmetry gives the displayed formula for `g(e(x,b))`. The underlying values of the restricted permutation and the chosen coordinates reduce to these same group actions, so the final source equality is definitionally aligned.

`uniform_transporter_equations` chooses q as the quotient image of g, independent of b. It then chooses each p from the image of the corresponding actual local stabilizer element. The local parameters depend on the input block, not on the individual point x. This derives the uniform local-action hypothesis required by the concrete wreath helper; it does not assume that hypothesis as an input to the block-system construction.

## Concrete wreath implementation and composition

The preserved wreath action uses the convention `(x,b) ↦ (p_b(x),q(b))`. With this convention, composing two actions gives local component `p_(s(b)) * r_b` and top component `q * s`; the source's multiplication and inverse formulas agree with those expressions.

Local parameters can be recovered without nonemptiness of the local domain. Recovering the top parameter uses a point of that domain, which the source states explicitly. The chosen top parameter becomes a homomorphism under this hypothesis, and its kernel embeds injectively into the pointwise group of local components. The kernel multiplication calculation uses top parameter one, making the local multiplication pointwise as required.

The finite function-group solvability argument handles the empty index type and then uses a head/tail sequence for the successor case. An element in the tail kernel is exactly represented by its head value. Solvability of an arbitrary finite-index function group is transferred along an actual finite-index equivalence. The general wreath-solvability theorem treats an empty local domain separately, where the relevant permutation group is trivial. No unstated Pi-solvability instance is assumed.

The new `embedding` uses the constructed coordinate equivalence and the proved uniform transporter equations. Its injectivity follows from injectivity of coordinate transport, so it is a faithful group homomorphism. `embedding_intertwines` identifies it with the actual transported action, and `transported_group_le` gives subgroup inclusion after that explicit relabelling. These are stronger interfaces than merely counting or assigning unrelated local parameters.

The transitivity of the full container follows from the already proved transitivity of P and Q. A constant local family and a suitable top permutation send any point of the product to any other.

## Solvability and finiteness

The quotient image is soluble as a surjective image of D. The base stabilizer is soluble as a subgroup of D, and the base image is then a surjective image of that stabilizer. These results do not require transitivity. The source does not assume solvability of the constructed wreath container.

For finite original α, the quotient and every fiber are finite. The copied wreath theorem then supplies solvability from the two actual soluble images and the finite quotient index type. Its use of the kernel extension, subgroup injection, and surjection interfaces agrees with the current [Mathlib Solvable documentation](https://leanprover-community.github.io/mathlib4_docs/Mathlib/GroupTheory/Solvable.html), independently inspected earlier in this session. Documentation evidence remains separate from elaboration at the pinned revision.

The coordinate equivalence gives an exact equality between the original degree and the product of the base-fiber and quotient degrees. The source supplies finite quotient and fiber instances and rewrites `Nat.card` of the product. It does not assume equal-sized fibers as an unexplained input; the common-fiber coordinate equivalence establishes the required uniformity.

## Endpoints and inherited parameters

The coordinate construction has an explicit base point `x₀ : α`. Thus its nonempty-domain requirement is visible. The standalone quotient and fiber finiteness lemmas also apply when α is empty. A singleton action, the equality relation, and the universal relation are valid cases. The degree product can contain a factor equal to one; strict smaller factors are not a conclusion of these statements.

Several section variables intentionally disappear from individual interfaces when they are unused. This matters for later exact-type guards:

| Declaration group | Actual source dependencies to preserve |
|---|---|
| `block`, `Fiber` | Setoid and point/block arguments; no D or invariance input |
| `baseFiber_nonempty` | s and the base point |
| Quotient-action/image transitivity | D, s, invariance, transitivity; no base point |
| Quotient-image solvability | D, s, invariance, solvability of D |
| Base-image solvability | The preceding inputs and base point; no transitivity |
| Quotient/fiber finiteness | s, finiteness of α, and the selected block where applicable |
| `degree_product` | D, s, invariance, base point, transitivity, and finiteness of α, including hypotheses used by its coordinate proof |
| `container_isSolvable` | D, s, invariance, base point, finiteness of α, and solvability of D; no transitivity |

The generic wreath source permits independent universes for its local and top types. The actual base fiber and quotient constructed here both come from α, so the composition needs no universe lift or unexplained identification.

## Byte assembly, source policy, and provenance

Independent reconstruction confirms that the frozen wreath body, the block-coordinate body, and the composition fragment each occur exactly once in the standalone bundle. Apart from the two initial component imports and immediately following blank lines, the component bodies are preserved verbatim. The remaining bundle bytes are one `Mathlib` import, a status comment, and whitespace.

The exact unchanged adapter, SHA-256 `e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf`, passes its source-policy check on the block source, the full bundle, and the preserved wreath source. The composition fragment is covered through its exact occurrence in the full bundle. The prior independent wreath review is identified in the machine-readable report; this review also read that copied implementation in context.

The cached same-repository H3 source at Git blob `e37b5d863aa95c31b54984c8e6b60349c2e40626` contains the same quotient permutation pattern, `Quotient.fintype s`, representative induction, natural cardinality operations, and surjective-solvability transfer. Its cached bytes independently reproduce that Git blob. These observations support the named interfaces without claiming that the new sources have compiled.

The current 56-pair request and final manifest, the structural request template, and the original full 25-pair factor guard were hash-checked and are unchanged. No request, workflow, verifier, dependency, or source was edited by this review.

## Remaining scope and validation

This construction provides actual soluble transitive wreath containers in the coordinates of the chosen base fiber and quotient. It does not yet provide a fixed labelled finite catalog of all such containers, recursively smaller factor degrees, or a numerical bound on the entire container family. No full target conjecture is claimed.

The remaining formal gate is elaboration of the exact frozen bytes in the established pinned runtime, followed by actual guarded axiom reports through a separately authorized verifier route. That execution must resolve inferred section parameters, quotient reductions, subtype coercions, the choice definitions, and the solvability APIs against the pin. This review reports no compiler execution, kernel result, or actual axiom audit.
