# A complete nineteen-parameter enumeration ordered by squares

## Status

`W08OrderedParameters.lean` is **kernel checked in integrated pass23**, with 90 lines, 3,485 bytes, SHA-256 `7b22fd6fcbd8c1e51c5595df81eec1af9d23089e6e545a1355ef6691797a208b`. Its only import is `Mathlib`. All three requested dependency reports were accepted, and the run emitted a fresh compiled module. It introduces no dependency on the project's geometry, worker, or catalogue declarations. Its previous source failed pass22 as recorded below; the unchanged replacement bytes passed the actual retry whose exact evidence is appended at the end.

The file supplies the finite ordering adapter needed after obtaining a nineteen-element real parameter set. It does not assume that squaring is injective, that the parameters are positive, or even that they are nonzero. Those geometric conditions can be supplied separately where needed.

## Exact result

For every finite real set `S` with `S.card = n`, the main theorem constructs

~~~lean
∃ t : Fin n → ℝ,
  Function.Injective t ∧
  Finset.univ.image t = S ∧
  Monotone (fun i => t i ^ 2)
~~~

`exists_nineteen` specializes this result to `Fin 19`. The guard independently expands injectivity, exact range, and monotonicity:

~~~lean
∃ t : Fin 19 → ℝ,
  (∀ i j, t i = t j → i = j) ∧
  (∀ x : ℝ, x ∈ S ↔ ∃ i : Fin 19, t i = x) ∧
  (∀ i j, i ≤ j → t i ^ 2 ≤ t j ^ 2)
~~~

In particular, the last relation is weak ordering. Distinct indices may have equal squares. The exact image condition makes the enumeration cover every original value rather than selecting one representative for each magnitude.

## Genuine finite ordering and preservation of ties

The proof sends each original real number `x` to the key

\[
k(x)=(x^2,x)
\]

in the standard lexicographically ordered type `ℝ ×ₗ ℝ`. This key is injective because its second coordinate is `x`. No injectivity of the first coordinate is used. Thus the finite key image `K` has exactly `n` elements.

Pinned Mathlib's `Finset.orderEmbOfFin` gives the increasing complete enumeration of `K`. Its implementation uses the actual sorted finite set and its order isomorphism, rather than an assumed sorted enumeration. Project the enumerated keys to their second coordinate to define `t`.

For each index `i`, membership of its key in `K` proves

\[
k(t_i)=\text{the enumerated key at }i.
\]

This identity supplies both needed facts about projection. Equal projected values give equal keys, hence equal indices by the order embedding's injectivity. Projecting the exact finite image of the order embedding gives exactly `S`, because projecting `k(x)` recovers `x`.

Finally, the first coordinate of a lexicographic ordered pair is monotone. Applying that fact to the ordered keys gives `t i ^ 2 ≤ t j ^ 2` whenever `i ≤ j`. Equal first coordinates do not threaten this implication or the injectivity argument, which uses the full key.

For example, the nineteen-element set of integers from `-9` through `9`, viewed as reals, is ordered by these keys as `0, -1, 1, -2, 2, …, -9, 9`. Its repeated squared values remain repeated in the sequence. This illustrates the allowed tie behavior; it is not an additional formal premise or a separate computational certificate.

## Exact API provenance

The implementation was checked against these exact public Mathlib sources at commit `0df444a360eaa60ab8c11dca51a86af692955474`:

- [Finset/Sort.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Finset/Sort.lean), Git blob `739519ada9a00f41e86b668a426321f840edd930`: `orderEmbOfFin`, `orderEmbOfFin_mem`, and `image_orderEmbOfFin_univ`, including the sorted-list construction behind the embedding.
- [Prod/Lex.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Prod/Lex.lean), Git blob `dee018f50a0c4178ebce81dade6dbd2107a6d1b7`: the genuine lexicographic linear order and `Prod.Lex.monotone_fst`.
- [Order/Lex.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Order/Lex.lean), Git blob `c02b60cf85b1ac0994d70afb82c8355ee80e3c21`: the explicit `toLex`/`ofLex` equivalences and their cancellation law.

The finite-image cardinality and composition facts are the same pinned Mathlib APIs used in the separately reviewed ConicTransfer adapter. The intended runtime remains Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.

## Reports and verification scope

The exact source passes the conservative declaration-pattern preflight and has these three unique report requests:

~~~text
W08OrderedParameters.exists_ordered_parameters
W08OrderedParameters.exists_nineteen
W08OrderedParametersGuards.nineteen_explicit
~~~

The actual hosted invocation in pass23 supplied a newly emitted compiled module and allowed-dependency reports for all three declarations. The result is purely a finite enumeration theorem. It does not assert a geometric realization, a rainbow subset, or any catalogue conclusion, and it leaves all previously accepted proof files unchanged.

## Bounded independent review

An independent read-only review of source SHA-256 `42f502d1c35c6d89b5d0e38cee1d0637f940eb5c73b9b772244bae1d153460fe` found no concrete mathematical, API, or guard blocker. The reviewer independently fetched the exact pinned `Sort.lean` and `Prod/Lex.lean` files above and checked the argument order and types of the used membership, exact-image, and first-coordinate monotonicity lemmas. The review also checked the key/projection identity, injectivity, preservation of equal squares, the exact range guard, and the empty-set case of the generic theorem.

No source edit was made during that review. This bounded review did not establish compiler acceptance; the subsequent actual run found the finite-image simplification failure recorded below.

## Actual pass22 failure and bounded repair

The complete compiler log from [run 46384340767](https://github.com/tharunekam/open-math-agents/actions/runs/46384340767), job `141733349848`, at repository commit `ff745c623189203ce5c2ea924287e5e76d33d1a4` contains exactly one error, at line 45 of the original source. The checked source has SHA-256 `42f502d1c35c6d89b5d0e38cee1d0637f940eb5c73b9b772244bae1d153460fe`; its complete log has SHA-256 `9f697e89ad22733ff3d4352fd923c9a642c4daeeb84f8e92fe9a5d96ea9cdef5`.

The attempted `simpa only` left an image of the identity function on the right and an unfolded projection expression on the left. Lean did not identify that result with the required `Finset.univ.image t = S`. All three subsequent dependency reports included the recovery dependency `sorryAx`, so this module was rejected. The log contains no other compiler errors.

The replacement changes only this failed finite-image proof. It proves membership in both directions. For a projected enumerated value, membership of its key in `K = S.image key`, together with `key_t` and key injectivity, proves membership in `S`. Conversely, an element of `S` gives a key in `K`; the exact image theorem for `orderEmbOfFin` supplies its index, and `key_t` plus key injectivity recovers the original value. This avoids relying on simplification of the identity-function image or on local definition unfolding.

A byte comparison against the failed artifact verifies that every theorem statement, all other proof blocks, the independent guard, and the three report commands are unchanged. The declaration-pattern preflight and the report-count check passed for the new candidate. Those preparation checks did not establish acceptance; the subsequent successful pass23 below supplied the required actual invocation, fresh compiled output and three allowed-dependency reports.

## Actual pass23 success

The exact source passed [run 46388512675](https://github.com/tharunekam/open-math-agents/actions/runs/46388512675), job `141746339671`, at review commit `1d60f0180082d4f2be63d159f106a06c888b8073`. The complete integrated result is `kernel_checked`: thirteen modules, 122 requested reports, and both original geometric dependency probes passed, with no recorded faults.

The preserved artifact is `15362746349`; its archive is 6,574,136 bytes with SHA-256 `b380b1f2ed8617e5e95aa264fb3a0e450d7a62a54d0506f43904a55e7156caaa`. The coordinator verified the archive and run bindings. This module's source, complete log and fresh compiled output were independently read and rehashed from the extracted artifact; the artifact source is byte-for-byte identical to the frozen repository source.

| Record | Exact value |
|---|---|
| Source SHA-256 | `7b22fd6fcbd8c1e51c5595df81eec1af9d23089e6e545a1355ef6691797a208b` |
| Complete log SHA-256 | `01be2bbcedce64196f2313ac8f33109f2dafe948ed674403d26d46be38d3cd38` |
| Compiled `.olean` SHA-256 | `b2a5971b5a346ddd7d13ad7e6c793130be2f2beb6ddfff190ec132fa598cec57` |
| Compiled output size | 84,872 bytes |
| Compiler result | Exit `0`, no timeout, 4.977 seconds |
| Accepted reports | 3 |
| Prepared graph SHA-256 | `c43e54b606ffbd05803902f5d1b8d9eda1da407ebbc56c9c9a5d21a52a8ca4bf` |
| Runtime environment SHA-256 | `b803ceca2153eec7ca759180080c44ad7f1416560bcd3a1b308028159a98ccf3` |

Every requested declaration reports only `propext`, `Classical.choice`, and `Quot.sound`; no recovery or additional axiom appears. The actual runtime was Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, with pinned Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The frozen Lean source was not edited for this evidence update; its historical pre-check comment remains part of the accepted byte sequence.

Acceptance is for the stated helper theorems and their expanded guards. The final result explicitly retains `official_checked: false`, `catalog_obligation_closed: false`, and `new_submission: false`; this run neither invokes the catalogue checker nor claims closure of the full problem.
