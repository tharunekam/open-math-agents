# Independent review: ordered factorization chain count

## Verdict and exact source

**Pass ordinary mathematics and Lean source review. No concrete correction requested.** Both definitions and all fourteen theorem proof bodies were read. The argument proves the intended cardinal bound for actual ordered lists, including the empty-list and zero-bound cases.

- Source: `resume2-counting/FactorizationChainCount.lean`.
- SHA-256: `a4277d148c8384f2e61b97e1c3dafc0ff329ca730666f3ecbe756e9322f5830f`.
- Git blob: `a74c6c7956698e470de34a2bc403c48897c42c13`.
- Size: 9,121 bytes, 237 lines.
- Declarations: thirteen public theorems, one private arithmetic theorem, and two definitions.
- Reviewer: `/root/live_proof_review`, independent of the new endpoint and factorization proof author `/root/counting_formalization`.

Two arithmetic bodies follow the earlier arithmetic helper, authored by this reviewer and separately independently reviewed by `/root/repository_scope_audit`. Their preservation is checked below. The newly authored endpoint, injection, finiteness, and final chain-count arguments are independently reviewed here.

This is not a compilation, kernel-verification, or actual axiom-dependency result. No full container theorem or H2 acceptance is claimed.

## Endpoint representation and elementary properties

The recursive definition

`endpoints [] = ∅`

`endpoints (a :: l) = insert a ((endpoints l).image (fun b => a+b))`

is exactly the set of nonempty prefix sums. It is allowed to collapse repeated prefix sums for general lists; all injectivity claims correctly impose strictly positive entries.

The membership theorem `mem_endpoints_cons` has the correct equality orientations for the inserted head and the image witness. `head_mem_endpoints` supplies the first endpoint, and `head_le_of_mem_endpoints` correctly proves that every endpoint of a natural-number cons list is at least its head, even without positivity of the tail.

`endpoint_pos` uses the positive head and that lower bound. It does not silently assume that a nonempty list has already been inferred: the empty case is eliminated explicitly by impossible finite-set membership.

`endpoint_le_sum` is valid for every natural-number list. For a head endpoint, the bound is `a ≤ a + l.sum`. For a translated endpoint `a+t`, the induction hypothesis gives `t ≤ l.sum`. These are precisely the two branches of the recursive membership theorem.

## The central injectivity argument

### Cancel a common head

In `tail_endpoint_mem_of_cons_eq`, an endpoint `k` of a positive tail satisfies `k > 0`. Its translate `a+k` is an endpoint of the full list. After using equality of the two full endpoint sets, membership in the second set gives either `a+k = a` or `a+u = a+k` for a second-tail endpoint `u`.

The first case contradicts `k > 0`; the second cancels addition to give `u = k`. Therefore the first tail's endpoint belongs to the second tail. This lemma correctly needs positivity only for the tail supplying the endpoint. It does not need positivity of the common head or of the target tail for this one-way implication.

### Recover the entire positive list

`endpoints_injective_on_positive` handles both empty/nonempty mismatches by exhibiting the nonempty list's head in the supposedly empty endpoint set.

For two nonempty lists, each head belongs to the other endpoint set. The head lower-bound theorem gives `a ≤ b` and `b ≤ a`, hence the heads are equal. Tail positivity is inherited from the original hypotheses. Applying common-head cancellation in each direction gives equality of the tail endpoint sets, and the induction hypothesis recovers the tails.

This argument preserves order and multiplicity. For instance, the endpoint sets of `[2,3]` and `[3,2]` differ at their first endpoint, and `[2,2]` differs from `[4]` by its intermediate endpoint. The essential positivity restriction is retained: `[1]` and `[1,0]` would otherwise collide.

The proof does not need sorting, a minimal-element API, a finite-set cardinal equality, or an assumed reconstruction theorem.

## Binary coding on exactly n coordinates

`endpointCode n l` records membership of `i+1` in the endpoint set, using the two distinct elements of `Fin 2`.

In `endpoint_mem_of_code_eq`, a source endpoint satisfies `1 ≤ k ≤ n`. Thus `k-1 < n`, so the chosen coordinate is a valid element of `Fin n`, and `(k-1)+1 = k`. Equality of the code functions gives equality at this coordinate. If the target list lacked the endpoint, simplification would give `(1 : Fin 2) = 0`, and applying `Fin.val` would give the impossible natural equality `1 = 0`.

The theorem correctly requires positivity and a sum bound only for its source list. The subtype injection theorem applies it in both directions, using each list's own hypotheses, then invokes positive-list endpoint injectivity. There is no reliance on endpoints outside the available coordinates.

The use of coordinates `0,...,n-1` to represent endpoints `1,...,n` is exact. Endpoint `n` is represented by coordinate `n-1`, and endpoint zero is excluded by positivity. When `n = 0`, no positive endpoint can satisfy the bound; the code space is the one-element function space on `Fin 0`, and the only bounded positive list is empty.

## Finiteness and the positive-list cardinal bound

`finite_bounded_positive_lists` derives finiteness of the list subtype from the proved injection into `Fin n → Fin 2`. The subtype's finiteness is therefore established by the file; it is not an extra premise or an accidental use of `Nat.card` on an infinite type.

`card_bounded_positive_lists_le` applies the same injection in the correct direction and uses

`Nat.card (Fin n → Fin 2) = (Nat.card (Fin 2))^(Nat.card (Fin n)) = 2^n`.

The explicit finite instance is compatible with the injection proof. The resulting inequality counts distinct underlying lists, not labels or a collection with repetitions.

## Arithmetic and ordered factorization lists

The private two-factor lemma proves `a+b ≤ a*b` for `a,b ≥ 2` through the nonnegative offsets `a=u+2`, `b=v+2`. Its polynomial difference is `uv+u+v ≥ 0`.

`sum_le_prod_of_two_le` treats the empty list and singleton separately. For a nonempty tail, its sum is at least two, hence its product is at least two by the induction hypothesis; the two-factor inequality then combines the head with that tail product. This avoids incorrectly applying the two-factor inequality to the empty tail, whose product is one.

`card_factorization_chains_le` sends a list with every factor at least two and product `n` to the same list regarded as a positive list of sum at most `n`. Positivity follows from the lower bound two, and the sum bound follows from `sum ≤ prod = n`. Equality in the target subtype gives equality of underlying lists, so the map is injective. The source subtype also receives a finite instance from this injection. Composition with the positive-list cardinal bound proves

`Nat.card {l : List ℕ // (∀ a ∈ l, 2 ≤ a) ∧ l.prod = n} ≤ 2^n`.

The empty chain has product one and is correctly included at `n = 1`. At `n = 0`, no ordered factorization with factors at least two exists, and the general inequality remains valid without a positive-degree hypothesis. No length factor is missing: all lengths are encoded simultaneously in endpoint subsets of the same `n` coordinates.

## Lean source review and remaining elaboration obligations

The source consistently uses the standard finite-set membership and extensionality interfaces. The image-membership witness equation is oriented as required by subsequent arithmetic. The partially applied tail and endpoint-membership lemmas have the expected implication types at the `Finset.ext` goals; the endpoint parameter is inferred from those goals.

Subtype extensionality in the two injections compares only the underlying lists. The local `Fin n` index is constructed from the exact positive lower and bounded upper endpoint inequalities. `congrFun` evaluates the code equality, and `congrArg Fin.val` compares the actual natural coordinate values.

The cardinality and finiteness patterns are supported by previously read same-repository source: the exact target reduction at commit `528f38f78a24a16b211dc1bb4b27fe3e1b376221`, Git blob `6794c43a04cce6cfdead924756ed42efa19fc949`, and H3 at that commit, Git blob `e37b5d863aa95c31b54984c8e6b60349c2e40626`. They exhibit the injection-based cardinal bounds, `Nat.card_fun`, `Nat.card_fin`, and `Finite.of_injective` patterns. These observations do not certify the new finite-set and code-evaluation elaboration.

The remaining compiler obligations are specific: simplification of `Finset.mem_insert` and `Finset.mem_image`; implicit endpoint arguments in extensionality branches; simplification at the locally defined `Fin` index; reduction of the two `Fin 2` values after `congrArg Fin.val`; instance inference for finite function spaces and the two list subtypes; and acceptance of the arithmetic tactics. No concrete mismatch was identified, so no speculative rewrite is requested.

## Byte, provenance, and policy checks

The two arithmetic proof bodies were compared with `CoarseContainerArithmetic.lean`, SHA-256 `bace6dc2d66c8eb36c1092710da7f474c377baa53625ea05b6ad4864ac116652`. The two-factor body is identical after trimming boundary whitespace. The list sum/product body differs only by putting its final `by` and `simp` on one line; all other content is identical. The theorem name and private/public presentation differ as documented, without changing the mathematics.

The arithmetic source's independent review is `resume2-arithmetic-review/REVIEW.json`, SHA-256 `0d83088655524c291d12621c9808686a9fb86515213b2f5dd4929b7b5ffba7cd`.

The exact source and development-note identities in the author's original manifest were verified. The source passes the pure local lexical policy of the unchanged existing helper adapter, SHA-256 `e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf`. No placeholder proof, added axiom, executable directive, non-Mathlib import, or catalogue target declaration appears. `BYTE_AND_POLICY_CHECK.json` records these checks and the exact copied-body comparison.

The earlier helper sources and request packets were rehashed and preserved. The review used only local files and previously fetched source from `tharunekam/open-math-agents`. No new remote fetch, external mutation, workflow dispatch, runtime installation, other repository, or other workspace was used.

## Verification boundary

The next step is compilation of the exact frozen source with explicit full-type guards and actual transitive axiom reports through the existing owner-coordinated helper route. This file proves the proposed chain-counting component at the source level. The finite family of factor choices, its canonical group image, the affine and wreath constructions, and the full H2 transfer remain separate obligations.
