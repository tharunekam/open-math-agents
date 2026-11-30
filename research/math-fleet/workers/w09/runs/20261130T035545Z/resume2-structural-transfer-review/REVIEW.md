# Independent review: structural transfer to the exact H2 statement

## Verdict and source boundary

**PASS for ordinary mathematics and source review only; no correction requested.** I independently read all five new theorem bodies and the `FinLargeOrbitTupleBound` definition authored by root. The exact frozen extension is `resume2-structural-transfer/StructuralTransfer.inc`, SHA256 `ee94c54eb0f9bec1bc311608bff2cc1ce77b683ce1fa6f27faebce6f9baf6817`, 5,775 bytes / 119 lines. The full standalone bundle is `StructuralTransfer.lean`, SHA256 `5bfb79c5b4e737aa7c2f8a3522fc99903a89280eddcd606eab451ccb1b184955`, 249,302 bytes / 5,991 lines.

The review also checks the exact support-relabelling, actual-support, kernel-lift, and global-transfer interfaces used by these five proofs. I authored the inherited global-transfer and elementary-overhead code; those inherited bodies have a separate independent review by `/root/live_proof_review`, SHA256 `52d34793e47bd169a44a9678a61bf74e139178721c25f2cc08cd727fdf05348b`. Independence here is for the five new root-authored structural theorems and their integration. This is not a fresh independent mathematical review of all 334 inherited/public theorem bodies in the assembled file.

No compiler, kernel, or actual axiom result is claimed. The full statement remains an implication from explicit order and large-orbit tuple hypotheses. No candidate, earlier helper source, or existing verification request was edited.

## Precise outstanding large-orbit input

`FinLargeOrbitTupleBound C` quantifies over a soluble permutation subgroup on `Fin n`, assumes every actual `MulAction.orbit` has cardinal at least `C`, and returns an actual tuple of ambient permutations whose ordinary subgroup closure is exactly that subgroup. Its natural length `j` satisfies `32*j ≤ n`.

This is an ordinary generating-tuple statement. It is not a normal-closure rank, a module-generator count without an augmentation argument, or a claim that all subgroups of a large-orbit container are short-generated. The condition is required for the particular permutation group to which the theorem is applied. The threshold `C` is fixed before the error function or target degree in the final implication.

The new code does not prove this input. Its purpose is to transport this precise input to the actual large-support subgroup appearing in the already-proved split and to finish the counting implication.

## 1. Trivial kernel for an injective homomorphism

`ker_eq_bot_of_injective` is proved elementwise. If `f g=1`, composing with `f.map_one.symm` gives `f g=f 1`; injectivity then gives `g=1`. Conversely, the identity maps to the identity. The kernel and bottom subgroup predicates reduce to those equalities in the two branches. No surjectivity or finiteness hypothesis is introduced.

## 2. Actual large-image tuple transport

`actual_large_image_tuple` starts with `J : Subgroup (largeImage i C)` and the actual orbit-size lower bound for its faithful permutation image

```lean
J.map (largeImage i C).subtype
```

on `LargeSupport i C`. This is the correct image: it is the action of `J`, not the full large container's action.

The fixed equivalence `e : Fin (Nat.card (LargeSupport i C)) ≃ LargeSupport i C` is valid for every finite support, including an empty one. The homomorphism

```lean
π := (inCoordinatesHom e).comp (largeImage i C).subtype
```

has source the actual large-image group and target the full permutation group on the fixed finite labels. With the inherited convention `inCoordinates e f = e⁻¹ f e`, this is the correct direction for moving an action on the support onto `Fin`.

Injectivity of `π` is established by the injectivity of coordinate conjugation followed by subtype extensionality. The local definition of `π` reduces to that composite; there is no assumed isomorphism or surjectivity onto the full symmetric group.

The explicit subgroup-map equality

\[
J.\mathrm{map}(\pi)
=(J.\mathrm{map}(\mathrm{subtype})).\mathrm{map}(\mathrm{inCoordinatesHom}(e))
\]

is proved with witnesses in both directions. In the forward branch the inner image witness is the same element of the actual large-image group, and the outer witness is its underlying support permutation. In the reverse branch both stored image equalities are eliminated and the same original element is used as preimage. The equality orientation matches `Subgroup.map` membership.

`largeSubgroup_isSolvable` supplies solubility of the actual `J` from the soluble large-image group. The proved map-solvability theorem then supplies solubility of `J.map π`. The actual orbit bound is transported by the independently reviewed `card_coordinate_orbit`: the finite-label point `x` corresponds to `e x` in the support. The proof's rewrite direction gives exactly the available lower bound at `e x`.

Applying `FinLargeOrbitTupleBound C` therefore returns a tuple `y` whose closure is `J.map π`, with `32*j ≤ Nat.card (LargeSupport i C)`. The latter degree is definitionally `largeDegree i C`; the source does not replace a support cardinal by an unproved sum identity.

The proved `BoundedOrbitCounting.exists_lifted_generators π J y hy` then chooses actual entries in `J` and reconstructs

\[
J=(J\cap\ker\pi)\vee\langle z\rangle.
\]

Injectivity makes the kernel bottom. The intersection and join simplify to give `J = closure(range z)`, and the final symmetry matches the requested ordinary-generation equation. There is no remaining kernel generator hypothesis, and no normality of `J` is needed for this reconstruction.

This step also handles an empty large support. The finite label has size zero, the large-image group injects into the trivial permutation group, and the supplied large-orbit premise returns a tuple with length zero. The kernel-lift reconstruction remains valid at that empty tuple. No fictitious support point or positive-support premise is used.

## 3. Uniform floor budget

`actual_large_image_uniform_budget` applies the preceding theorem independently to each admissible `J`. The inequality `32*j ≤ largeDegree` implies

\[
j\le\left\lfloor\frac{\mathrm{largeDegree}}{32}\right\rfloor.
\]

This is an exact natural-number division inequality. The source uses `omega`, whose remaining runtime obligation is the Presburger arithmetic with the constant divisor `32`; there is no rounding-up error in the mathematical statement. The resulting tuple may have a different shorter length for each `J`; the earlier kernel-counting machinery already pads shorter tuples with identities where a common exact length is required.

Crucially, the uniform statement still assumes the actual orbit lower bound for the particular permutation image of `J`. It does not strengthen the generator input to every arbitrary subgroup of `largeImage i C`.

## 4. Per-container transfer

`per_container_transfer_of_order_and_large` takes the explicit finite-label soluble order theorem and the explicit large-orbit tuple input. It unfolds the exact `PerContainerTransfer C` interface, retaining the arbitrary monotone real error function and its literal H2 small-orbit premise.

The chosen common tuple budget is `k = largeDegree i C / 32`. The natural division inequality gives `32*k ≤ largeDegree i C`. The source calls the independently reviewed `SupportRelabelling.count_same_orbit_from_fin_hypotheses` with this budget, the original `g`, its monotonicity, the unchanged small-orbit premise, and the order theorem. The remaining generator hypothesis is exactly `actual_large_image_uniform_budget`.

The local target remains the ambient subgroup subtype with containment in `container n i` and equality of actual orbit relations. This is definitionally the `SameOrbitSubgroups` used by the global count. The proof does not substitute a bound for all subgroups of a container or infer that arbitrary contained subgroups have the container's orbits.

The positivity premise on total degree is available from the global interface but is not needed by this local construction. The support split and relabelling already permit empty small or large supports. No nonnegativity assumption on `g` or `g 0` is added.

## 5. Exact target-shaped implication

`target_H2_of_order_and_large` obtains one threshold `C` from the existential large-orbit premise, constructs the per-container transfer just reviewed, and invokes the independently reviewed global conditional theorem. That global theorem supplies `K=73`, handles the degree-zero count directly from the local premise, and proves the required bound for all natural degrees.

I compared the final conclusion with the exact pinned H2 text from `fleet-resume/target-reduction.lean`, SHA256 `a1dd496150dc4c80083fef30c8eacaaf2383a80ffc4997f309982b26d237e6c5`, Git blob `6794c43a04cce6cfdead924756ed42efa19fc949`. They agree modulo whitespace and the harmless local orbit-bound binder name `x` versus `i`. The existential threshold and nonnegative coefficient appear before the quantification over `g`; monotonicity and the exact local premise are retained; the final subtype is all soluble permutation subgroups, with coefficient `n²/16` and error `g n + K*n*sqrt n`.

The final theorem still takes two explicit mathematical hypotheses. A separate source development may supply the order theorem; this review does not claim that substitution has already been made or compiled. Even after that substitution, the existential ordinary large-orbit tuple theorem remains a substantive open input. A compilation of this file would validate the conditional implication, not prove those hypotheses.

## Exact assembly and validation boundary

`verify_sources.py` independently reconstructs the complete source from these four exact bodies:

- Reviewed support-relabelling bundle `5935e1e81df3a5a344bb5bbd8170cbd9080a6319dabba63405bacb59bd2558c9`.
- Reviewed elementary overhead `220972c5d8d61e55624fbe4a3df87559c294fd591bed14ecc3de389edd4f5ab9`.
- Reviewed global-transfer fragment `d0bf669eaeccfe7eb8460cda9868215540e7f8fff5732ba59894d942b8d0b611`.
- The new structural fragment `ee94c54eb0f9bec1bc311608bff2cc1ce77b683ce1fa6f27faebce6f9baf6817`.

Only the two shared import lines and outer body whitespace are normalized. Each body occurs once, and the standalone file has one Mathlib import. The script checks the five-theorem/one-definition inventory, explicit classical scope, conservative absence of admission/new-axiom/native-execution tokens, balanced delimiters, the source-byte limit, and unchanged 56-pair and 58-pair request hashes. It also performs the stated exact target comparison.

The source is below the existing `262144`-byte cap at `249302` bytes. No runtime policy or limit was changed. No new external read, other project repository access, or remote mutation was made during this review.

Unperformed compiler obligations remain: unfolding the local composite homomorphism in its injectivity proof, nested image-membership patterns, coordinate-orbit rewriting, inferred finite and soluble instances, definitional reduction of `largeDegree`, the kernel reconstruction simplification, and `omega`'s two natural-division goals. No concrete source failure was identified. All verdicts here are source/mathematics judgments, separate from actual pinned compilation and axiom reports.
