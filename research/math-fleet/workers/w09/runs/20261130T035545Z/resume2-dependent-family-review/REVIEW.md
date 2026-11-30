# Independent review: finite dependent families and factorization choices

## Verdict and reviewed bytes

**Pass ordinary mathematics and Lean source review. No concrete correction requested.** The six new dependent-family theorems and six new composition theorems were independently reviewed in full. The factorization dependency is the exact previously reviewed source, preserved in the bundle after removal of its import header and following blank line.

| Source | SHA-256 | Bytes |
| --- | --- | ---: |
| `FiniteDependentFamilyCount.lean` | `0b0ed85f73aed9476db752e904b39710fdf10cdb9659d09a1183465427ccfdda` | 5,703 |
| `FactorizationChoiceExtension.lean` | `7745fac7ee88f72dbd0e215d0ca8171daab32c8d572c682670e2580e7b5307a8` | 3,248 |
| `FactorizationChoiceBound.lean` | `6ce928426b1857ce74ad8fd88b9663e7e5bb67d39c1cd766d81135f4dc16870b` | 18,283 |

All three files are under `resume2-counting`. The extension is a source fragment, not a standalone compilation unit. The complete bundle has 25 public theorems: thirteen existing chain theorems, six dependent-family theorems, and six new composition theorems. It also contains the existing private arithmetic support proof.

The reviewer `/root/live_proof_review` is independent of the new source author `/root`. The exact prior chain review is reused for the copied dependency; it is not promoted to a compiler-checked dependency. No Lean compilation, kernel result, actual axiom audit, container-cover theorem, or full H2 result is claimed.

## The dependent choice type and product bound

`Choices A []` is the unit type, and `Choices A (q :: l)` is `A q × Choices A l`. This is exactly one tuple of choices for an empty degree list and one independent factor choice for every later list entry. The construction retains repeated degrees as separate positions.

### `choices_finite`

The induction uses finiteness of the unit type at the empty list and finiteness of a product at a cons list. The tail induction hypothesis is installed as a local finite instance. No nonempty factor assumption is needed: an empty factor simply makes the corresponding choice product empty.

### `card_choices_le`

The empty list has one choice and satisfies `1 ≤ 2^(c*0)`. At a cons list, positivity of the head and tail is inherited from the explicit list hypothesis. The product cardinal identity, individual factor bound, and induction hypothesis give

`|Choices A (q::l)| ≤ 2^(c*q) * 2^(c*sum(l)) = 2^(c*sum(q::l))`.

The final rewrite first combines the complete product with the reverse `pow_add` rule, then expands the list sum and multiplication. It does not require a sign condition beyond the natural-number types. The factor-count hypothesis is needed only at degrees at least two, exactly as stated.

## The finite dependent-sum injection

### `card_sigma_le_const`

For each index `i`, the proof chooses a `Fintype` structure from the explicit `Finite (β i)` hypothesis. The standard finite equivalence sends a fiber element into `Fin (Fintype.card (β i))`; the bound `Fintype.card (β i) ≤ M` then lets the same natural coordinate inhabit `Fin M`.

The code of a dependent pair is `(i, encode i b)` in `ι × Fin M`. Equality of codes first gives equality of indices. Substituting the second index transports its fiber element into the first fiber. Equality of the natural coordinate values then gives equality in `Fin (Fintype.card (β i))`, and injectivity of the finite equivalence recovers equality of the original fiber elements. The final dependent pairs are equal.

This is a genuine injection, not an assumed family-cardinality inequality or an assumed uniformly supplied family of encodings. Each code retains its index, so values from different fibers cannot collide. The cardinality of the finite codomain is `Nat.card ι * M`, giving the claimed bound in the correct direction.

The dependent source and product codomain can live in different universes. The index and fiber variables have separate universes, and the proof uses an ordinary cross-universe injection; it does not identify their types or assume a common carrier.

### Empty and zero-bound cases

The proof remains coherent at `M = 0`. A hypothetical fiber element would map to a finite-equivalence coordinate strictly below its fiber cardinality and hence below zero, which is impossible. Thus constructing the `Fin M` value from that hypothetical element does not require an unsupported positive-`M` assumption.

An empty index type gives an empty dependent sum. Empty fibers are also allowed. No default index or default fiber element is chosen, and no inhabitance hypothesis is hidden in the use of the finite equivalences.

The exact Lean elaboration point is the passage from `congrArg` of the code equality to equality of the underlying finite-equivalence coordinate values. It is definitionally justified by unfolding the local `code` and `encode` lets and reducing the value projection of the constructed `Fin M`. The `subst j` step places both elements in the same dependent fiber before this comparison. No proof of heterogeneous equality is omitted mathematically.

## Indexed products and canonical images

### `card_indexed_choices_le`

The proof obtains finite instances for every choice fiber. The product bound and the degree-sum inequality give the uniform fiber bound `2^(c*n)`. Applying the dependent-sum theorem gives at most `|ι| * 2^(c*n)` tuples. The explicit index bound `|ι| ≤ 2^n` then yields

`2^n * 2^(c*n) = 2^((c+1)*n)`.

Both power comparisons use monotonicity over naturals, and the final exponent identity is polynomial arithmetic. The theorem does not assume its own dependent-family cardinality conclusion.

The cases `c = 0` and `n = 0` are admitted. At `c = 0`, each permitted factor has cardinality at most one. At `n = 0`, the degree-sum and factor-positivity premises force each occurring list to be empty, while the index bound permits at most one index. The same proof gives the resulting bound one without a positive-degree assumption.

### `card_range_le`

The map `d ↦ (build d, witness)` is a surjection onto the actual subtype `Set.range build`. A range element supplies a witness `d` with `build d = t`; that equality has exactly the orientation needed for `Subtype.ext`.

The domain's finiteness supplies a finite instance for the range through this surjection. The target type `T` itself can be infinite, empty, or in an unrelated universe. No target finiteness, default output, or target inhabitance is assumed. Different inputs producing the same output can only reduce the image cardinality.

### `card_constructed_family_le`

Finite choice fibers together with a finite index type give a finite dependent domain. The image bound composes directly with `card_indexed_choices_le`. All index, factor, positivity, and degree-sum hypotheses are explicit. The conclusion counts distinct actual outputs of the supplied construction; it is not a count of chosen presentations with an unproved multiplicity assertion.

## Six composition theorems

The definition `DegreeChains n` is exactly the subtype of ordered natural lists whose entries are at least two and whose product is `n`. Its empty list is therefore available at degree one.

1. `degree_chain_sum_le` applies the previously proved sum/product inequality and the chain's actual product equality to obtain the degree-sum bound.
2. `finite_degree_chains` injects chains into the proved-finite positive-list subtype with sum at most `n`. This explicitly proves finiteness instead of trying to infer it from a `Nat.card` inequality, which would be invalid for arbitrary infinite types.
3. `card_degree_chains_le` is the previous factorization-chain bound applied through the definitional chain alias.
4. `card_chain_choices_le` supplies the actual chain index type, its proved finiteness and cardinality, each chain's positivity proof, and the proved degree-sum bound to the general indexed-choice theorem.
5. `card_chain_image_le` supplies the same data to the constructed-image theorem, for an arbitrary target type and an arbitrary fixed construction from those tuples.
6. `card_chain_image_le_65` specializes the factor bound to `c = 64`; simplification of `64+1` gives the exact coefficient 65.

The new composition statements retain only the individual factor-count bounds and a construction function where appropriate. The index count, index finiteness, and degree-sum bounds are proved internally. They do not require a preassumed count of the desired image family.

For `n = 0`, the chain index type is empty and the resulting image is empty. For `n = 1`, the empty chain has one empty tuple. Repeated factors and alternative chains remain distinct inputs, while coincident constructed outputs are safely merged by the range operation.

## Source, universe, and API review

The unit/product recursion is universe-consistent with `Choices A l : Type u`. The dependent-sum theorem separates index and fiber universes, and the constructed-family theorem gives the target a third independent universe. The composition theorem specializes these parameters without forcing the chain subtype or the target to share the factor-family universe.

The finite instances are introduced where required: for each choice fiber, for the finite source/target of the dependent-sum injection, for the constructed range, and for degree chains. All natural cardinality estimates apply to types whose relevant finiteness is explicit or proved; no estimate relies on `Nat.card` returning zero for an infinite type.

The exact target reduction already exhibits `Nat.card_le_card_of_surjective`, `Nat.card_prod`, and the finite tuple-counting pattern. The previously read same-repository H3 source exhibits the injection-based `Finite` and cardinality constructions. No dependency repository was consulted. The particular generic `Fintype.equivFin` instantiation and dependent-pair elaboration have not been verified by a compiler in this session.

Remaining compiler checks include the local indexed `Fintype`/`Finite` instances, the precise `Fintype.equivFin` API, dependent substitution of the second fiber, definitional reduction of the local encoders under `Fin.ext`, unit/product cardinal simplification, finite Sigma inference, range-witness pattern elaboration, and the natural arithmetic rewrites. No concrete mismatch was found in the source, so speculative edits are not requested.

## Exact bundle and policy checks

Both standalone input bodies occur exactly once in the bundle after removing the initial `import Mathlib` line and its immediately following blank line. The chain body and dependent-family body are otherwise byte-for-byte preserved. The complete extension fragment is included exactly once without modification.

The remaining bundle prefix contains only one Mathlib import and a status comment; the inter-component separators contain only whitespace. There is no unaccounted executable text between the reviewed components. The author's bundle manifest matches its exact hash, Git blob, size, and dependency hashes.

The standalone dependent-family file and the complete composition bundle pass the pure source policy of the unchanged helper adapter, SHA-256 `e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf`. The extension fragment is checked through its exact inclusion in that bundle, not misrepresented as a standalone imported helper.

The existing four-helper request remains SHA-256 `4ac503295b4aa3c91bc66b24b78b1046ff3cb69acd6f55a161ae50a0b6e43999`, and its final manifest remains `9e6ef12c2ad470130e2cc6497517df576e80a8b99a5cabf1cc434a95cf4f677f`. These three future-candidate hashes are absent from that request. No source, guard, or existing request was edited during this review.

## Scope of the numerical result

The source supplies the finite counting bridge from bounded factor families to bounded images of their canonical constructions. It does not define the affine or wreath group construction, prove that the constructed groups are soluble/transitive, or prove that their conjugates cover all groups in the target class. Those structural statements remain separate obligations.

The next verification step is an exact-hash compiler run with independently reviewed full-type guards and actual axiom reports in a future authorized helper request. This review adds neither these candidates nor any new helper to the currently frozen batch.
