# Independent review: finite linear automorphism cardinality and subgroup bound

## Verdict and scope

**Pass ordinary mathematics and Lean source review. No concrete correction requested.** The seven new standalone theorems and three new composition theorems were reviewed in full. The bundle contains the exact previously reviewed generator and arithmetic source bodies, with only their first import line removed.

| Candidate | SHA-256 | Bytes |
| --- | --- | ---: |
| `resume2-linear-cardinality/LinearAutomorphismCardinality.lean` | `f90aa43de639418ce8dedf5e0d85865c090302c07246caf3398d4452806b53a1` | 5,203 |
| `resume2-linear-cardinality/LinearAutomorphismSubgroupBound.lean` | `020c981aaca41ce522290a8fbed4e7545e48da0ca4aea1b58e350ad58e9634d9` | 20,751 |

The reviewer `/root/live_proof_review` is independent of the author of the new linear-cardinality and composition source, `/root/repository_scope_audit`. The reviewer previously authored the copied arithmetic dependency; that dependency has its own independent review by `/root/repository_scope_audit`. This review does not describe the entire bundle as newly and independently authored or independently compiled.

No Lean runtime, compiler, kernel check, or actual axiom report was used. No formal helper acceptance, affine container construction, or full H2 result is claimed.

## Mathematical review of the seven new base theorems

### `card_linearEquiv_le_card_fun`

Forgetting the linear-equivalence structure sends each automorphism to its underlying function. Function extensionality makes this map injective. Since `V` is finite, the function space is finite and has cardinality `|V|^|V|`. The comparison direction is correct. This theorem does not require the field to be finite, and it does not assume the vector space is nontrivial.

### `two_le_card_field`

The map from `Bool` to the field sends `false` to zero and `true` to one. A field has distinct zero and one, so the four Boolean cases prove injectivity. The finite-codomain cardinality comparison gives `2 ≤ Nat.card F`. The result genuinely derives the lower bound rather than assuming it, and no prime-cardinality restriction is introduced.

### `card_linearMap_eq_pow_finrank_sq`

For a finite-dimensional vector space of dimension `d` over a finite field of cardinality `p`, the vector space of endomorphisms has dimension `d*d`. Its cardinality is therefore `p^(d*d)`. The candidate uses this dimension/cardinality formulation instead of constructing an explicit matrix equivalence.

The local `Fintype` instances are obtained from the explicit finite hypotheses. The linear-map type is finite because it injects into the finite function space; its local `Fintype` instance then supports `Module.card_eq_pow_finrank`. The conversion from `Fintype.card` to `Nat.card` preserves the exact exponent. Dimension zero is included: the endomorphism space has one element, matching `p^0`.

### `card_linearEquiv_le_pow_finrank_sq`

The forgetful map `e ↦ e.toLinearMap` is injective. Equality of the linear maps gives equality on every vector, and `DFunLike.coe_injective` then gives equality of linear equivalences. Its target is finite by the explicit local instance. Composing the cardinality comparison with the preceding exact count gives the desired automorphism bound.

The proof does not count only a quotient or conjugacy class of automorphisms. It bounds the full finite automorphism type.

### `exponent_le_of_pow_le_two_pow`

For `p ≥ 2`, `p^d ≤ 2^m` forces `d ≤ m`. If `d > m`, then

`2^(m+1) ≤ 2^d ≤ p^d ≤ 2^m`,

contradicting positivity of `2^m`. The implemented contradiction expands `2^(m+1)` to `2^m * 2`; this is linear in the opaque natural quantity `2^m`, so the final `omega` argument is appropriate. The proof covers `d = 0` and `m = 0` without an artificial positivity assumption on either exponent.

### `exists_dyadic_bracket`

The induction proves a bracket for `q = k+1`. The base uses `q = 1, m = 1`, satisfying `2^0 ≤ 1 ≤ 2^1`.

At a successor, if `k+2 ≤ 2^m`, the same `m` works and the lower bound remains valid. Otherwise the existing bound `k+1 ≤ 2^m` forces `k+1 = 2^m`. The new index `m+1` has lower endpoint `2^m ≤ k+2`, and its upper endpoint is `2^(m+1) = 2*2^m ≥ 2^m+1 = k+2`. Positivity of `2^m` supplies the final inequality.

For an arbitrary positive `q`, substituting `k = q-1` is justified by `1 ≤ q`; there is no unsupported cancellation of truncated natural subtraction. Exact powers of two remain in the lower bracket until the next integer, so no off-by-one gap appears.

### `card_linearEquiv_le_two_pow_sq`

The exact equalities for the field cardinality and dimension rewrite the automorphism count to `p^(d*d)`. The preceding exponent comparison gives `d ≤ m`. Therefore

`|GL(V)| ≤ p^(d*d) = (p^d)^d ≤ (2^m)^d = 2^(m*d) ≤ 2^(m*m)`.

All exponents are natural numbers, multiplication preserves the exponent inequality, and the final square notation is equivalent to `m*m`. The proof uses neither real logarithms nor a hidden equality `|V| = p^d`.

## Review of the three composition theorems

### `card_subgroup_linearEquiv_le_of_dyadic`

The automorphism type obtains an explicit finite instance from its injection into `V → V`. Its group structure is the ordinary composition group of linear automorphisms.

The field-cardinality lemma derives `2 ≤ p`. The new dyadic order bound gives `|GL(V)| ≤ 2^(m^2)`. The exact frozen generator theorem then proves

`|Sub(GL(V))| ≤ |GL(V)|^(m^2)`.

The exact frozen arithmetic theorem combines `m ≥ 1`, `2^(m-1) ≤ p^d`, and the order bound to obtain

`|GL(V)|^(m^2) ≤ 2^(64*p^d)`.

The source uses precisely these premises and the correct transitivity direction. A subgroup-counting inequality is not smuggled into its hypotheses. The result concerns all actual subgroups of the automorphism group.

### `card_subgroup_linearEquiv_le_of_card_eq`

The field lower bound implies `p > 0`, hence `p^d > 0` for every natural `d`. The dyadic existence theorem supplies all intermediate bracket assumptions internally. The final statement therefore retains only the exact field-cardinality and dimension equalities, together with the explicit algebraic, finite, and finite-dimensional typeclass hypotheses.

### `card_subgroup_linearEquiv_le`

This substitutes the actual cardinality and finrank into the preceding theorem using reflexive equalities. Its conclusion is

`Nat.card (Subgroup (V ≃ₗ[F] V)) ≤ 2^(64 * (Nat.card F)^(Module.finrank F V))`.

It needs no separately supplied numerical dimension, prime, dyadic index, or subgroup bound. It still correctly requires finite `F`, finite `V`, and `FiniteDimensional F V`; those are substantive hypotheses, not inferred acceptance of a larger target theorem.

For dimension zero, `p^d = 1` and the bracket `m = 1` is allowed. The trivial automorphism group has one subgroup, and the resulting bound by `2^64` is weak but valid. The case `F` of cardinality two is included without a strict-inequality assumption.

## Lean source/API assessment

The exact cached same-repository H3 source was independently inspected during this review:

- Commit: `528f38f78a24a16b211dc1bb4b27fe3e1b376221`.
- Path: `proofs/Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R2.H2.R1.H1.R1.H3.lean`.
- Git blob: `e37b5d863aa95c31b54984c8e6b60349c2e40626`.

It directly exhibits `Finite.of_injective DFunLike.coe DFunLike.coe_injective`, `Module.card_eq_pow_finrank`, `Module.finrank_linearMap`, `Nat.card_eq_fintype_card`, and injection-based natural cardinality bounds. It also exhibits the natural-power monotonicity interfaces and the implicit-exponent use of `Nat.one_le_two_pow`. These are pinned source observations, not compiler evidence for this new generic instantiation.

The type universes `u` and `v` consistently separate scalars and vectors. The field-only theorem has no vector-space occurrence in its type or proof, so its section variables do not introduce an unwanted vector argument. The finite-field section supplies the assumptions needed for both the endomorphism and automorphism calculations. No finite-cardinality comparison relies on the value of `Nat.card` for an infinite type.

The `toLinearMap` injection uses definitional compatibility between evaluation of the equivalence and its underlying linear map. The Boolean injection uses field nontriviality. The dyadic induction's arithmetic obligations use linear natural arithmetic after fixed-factor power rewrites. The `pow_mul` rewrites have the intended side and do not encounter the nested exponent-sum hazard found in the separately reviewed real-exponent helper.

Unverified compiler obligations remain: universe/typeclass elaboration of generic module-cardinality lemmas; function-like coercion inference for linear equivalences; availability of the inferred automorphism group instance; Boolean simplification; natural-power argument inference; and arithmetic tactic execution. No specific mismatch was identified from the available source, so speculative changes are not requested.

## Exact assembly, source policy, and prior reviews

The complete 20,751-byte bundle was independently reconstructed in memory from its fixed header, the three exact source bodies after removing the single initial `import Mathlib` line, and the literal three-theorem suffix. The reconstructed bytes equal the frozen bundle. The build script was read and its suffix parsed as data; it was not executed.

Each copied body occurs exactly once. The bundle has one Mathlib import and 26 public theorems: ten generator theorems, six arithmetic theorems, seven new linear-cardinality theorems, and three new composition theorems. The two private generator support proofs remain in the exact copied body.

The generator dependency remains SHA-256 `35a58cdb63aa80097e303d8be9b15040f04f087726b33d0b00b8653d05b2936e`, covered by `resume2-generator-review/REVIEW.json`. The arithmetic dependency remains SHA-256 `bace6dc2d66c8eb36c1092710da7f474c377baa53625ea05b6ad4864ac116652`, covered by the independent `resume2-arithmetic-review/REVIEW.json`. Copying these sources preserves their source-review status; it does not turn them into compiler-verified dependencies.

Both new candidate files pass the pure lexical source policy of the unchanged existing helper adapter, SHA-256 `e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf`. The original four manifest entries were also checked against their bytes and Git blob identities. These checks are recorded in `BYTE_AND_POLICY_CHECK.json`.

The previously frozen helper request, its manifest, the final generator request, and the generator guard were rehashed and left unchanged. This review involved only local files and cached source from `tharunekam/open-math-agents`; no other repository, workspace, account, runtime installation, workflow dispatch, or remote mutation was involved.

## Remaining verification boundary

The next useful verification is compilation of the exact source with explicit root-qualified type guards and actual transitive axiom reports through the existing owner-coordinated route. That evidence must cover the copied dependency bodies as well as the new composition. Even a successful run would establish this finite-linear counting component, not the affine structural theorem, wreath embedding, large-orbit generator theorem, or full H2 transfer.
