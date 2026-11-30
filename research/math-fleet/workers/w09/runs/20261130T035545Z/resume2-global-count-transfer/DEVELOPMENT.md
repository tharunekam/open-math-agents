# Global same-orbit count transfer and complete elementary overhead

## Outcome and source status

This package supplies the global counting and numerical step after the actual labelled-container construction. It injects soluble subgroups into the dependent sum of **same-orbit** subgroup families in the counted containers, bounds that sum by the actual number of indices times a real per-container bound, and proves the entire elementary overhead needed for coefficient `K = 73`.

The final theorem `GlobalSolubleCountTransfer.conditional_target_H2` has the exact expanded conclusion of the catalog H2 statement, with an explicit hypothesis `PerContainerTransfer C`. The source-check script compares this conclusion with the pinned target text modulo whitespace. The theorem is conditional; this package does not prove the large-orbit tuple theorem or claim unconditional H2.

The frozen complete source is `GlobalSolubleCountTransfer.lean`, SHA256 `4762ecfdd6199b03dbdd1d1c8a4e2adf58259b509f77ae574acc3d69958af351`, 202,228 bytes / 4,921 lines. Its new global fragment is `GlobalSolubleCountTransfer.inc`, SHA256 `d0bf669eaeccfe7eb8460cda9868215540e7f8fff5732ba59894d942b8d0b611`, 10,113 bytes / 212 lines, containing eleven new theorem bodies, two finite-instance proofs, two definitions, and two abbreviations. `ElementaryContainerOverhead.lean`, SHA256 `220972c5d8d61e55624fbe4a3df87559c294fd591bed14ecc3de389edd4f5ab9`, 3,548 bytes / 79 lines, contains the five new arithmetic theorem bodies and is also a standalone Mathlib-only candidate.

The new source passed independent ordinary-mathematical and Lean-source review by `/root/live_proof_review`, with no correction requested; actual Lean compilation remains unperformed. Exact-byte, assembly, scope, target-fidelity, and lexical checks have passed. No compiler result, kernel acceptance, or actual axiom report is claimed. Existing frozen sources and the 56-pair and 58-pair verification requests were not modified.

## The exact local family

For a concrete permutation subgroup `C`, the new abbreviation is:

```lean
SameOrbitSubgroups C :=
  {D : Subgroup (Equiv.Perm α) //
    D ≤ C ∧ orbitRelation D = orbitRelation C}
```

This is the ambient-subgroup form agreed with the independent support-split implementation. It retains the precise orbit condition needed for a large-orbit generating-tuple input. It does not count all arbitrary subgroups of a container on the strength of a generator bound that only applies to groups transitive on the designated fibers.

The source does not add a solubility predicate to this local family. This is harmless for the count: every local family element is a subgroup of an actual soluble container, and the injection only needs its containment and orbit equality. Keeping the literal ambient subtype also makes it match the support-split theorem without additional type conversions.

`SolubleSubgroups n` names the exact subtype counted in H2. Both it and every finite-domain `SameOrbitSubgroups C` receive finite instances from the finite ambient permutation group.

## Injection and real finite-sum count

For each `D : SolubleSubgroups n`, the proved actual-container coverage theorem supplies an index `i`, containment `D ≤ container n i`, and equality of the container's actual orbits with `D`'s orbits. The source reverses that last equality to construct a member of `SameOrbitSubgroups (container n i)` and remembers the original ambient subgroup as the second component of a dependent pair.

`exists_injective_container_code` proves injectivity by projecting a dependent pair to its underlying ambient subgroup. This projection is well typed even when the first components differ: the underlying permutation subgroup type is independent of the index. Equality of codes therefore gives equality of the original subgroup values, and subtype extensionality finishes. This avoids needing the selected container itself to be uniquely determined by `D`.

`card_soluble_le_same_orbit_sigma` applies the finite cardinality injection theorem. The target is an actual dependent sum over the concrete counted index; no generic family-existence or index-count conclusion is assumed.

`card_sigma_real_le_const` handles a real uniform bound directly. For finite index and fiber types, the finite Sigma cardinal formula and natural-to-real casts identify its cardinal with the sum of the real fiber cardinals. Pointwise bounds by `M` give a sum of constants, hence `card(index) * M`. The lemma needs no integrality assumption and no nonnegativity assumption on `M`. If the index is empty, both sides are zero; otherwise the individual cardinal bounds themselves constrain `M`.

`card_soluble_le_index_mul` combines this with the already-proved actual index bound:

\[
\#\{D\le\operatorname{Sym}(n):D\text{ soluble}\}
\le n^n\,n!\,2^{65n}\,M.
\]

This last multiplication uses `0 ≤ M`. In the exponential application `M = 2^(n²/16+a)`, positivity holds for every real `a`, including negative values. No sign condition is added to the error term.

## Complete overhead proof

The arithmetic file removes the previously exposed logarithm premise.

1. `factorial_le_self_pow` uses the official elementary Mathlib theorem `Nat.factorial_le_pow`, with its exact explicit natural argument. Its conclusion `n! ≤ n^n` includes zero.
2. `logb_two_le_four_sqrt` proves `Real.logb 2 n ≤ 4 * Real.sqrt n` for every natural `n`. Apply `log x ≤ x` to `x = sqrt n` and use `log(sqrt n) = log n / 2` to obtain `log n ≤ 2 sqrt n`. The inequality `1 - 2⁻¹ ≤ log 2` gives `1/2 ≤ log 2`, hence positivity of the denominator and `2 sqrt n ≤ 4 sqrt n * log 2`. Division by that positive denominator proves the result. This proof uses only the nonnegative square root and standard logarithm inequalities; it requires no calculus implementation or estimate of a rounded numerical constant.
3. `nat_power_eq_two_rpow_logb` uses the exact identity `2^(log₂ n) = n` for `n ≥ 1`, then the same `Real.rpow_mul` and `Real.rpow_natCast` pattern as the pinned target reduction. It proves the equality between a cast natural power and the corresponding real exponential.
4. `labelled_overhead_nat_le` combines the factorial estimate with `n^n * n^n = n^(2*n)`.
5. `labelled_overhead_le_two_rpow` casts that inequality and proves

\[
n^n n! 2^{65n}
\le 2^{2n\log_2 n+65n}\quad(n\ge1).
\]

The new global theorem `count_of_per_container_positive` takes the exact real bound `2^(n²/16+a)` for each same-orbit family, multiplies by this actual overhead, and combines the powers of two with the reverse `Real.rpow_add` rewrite. It then applies the unchanged reviewed `BoundedOrbitExponent.absorb_container_overhead`, now supplying the newly proved logarithm bound. Its conclusion is

\[
\#\{D\le\operatorname{Sym}(n):D\text{ soluble}\}
\le 2^{n^2/16+a+73n\sqrt n}.
\]

The coefficient is the exact existing `65 + 2*4 = 73`; the separate absorption lemma uses `sqrt n ≥ 1` for positive natural degrees.

## Degree zero and arbitrary error signs

`SmallOrbitBound C g` is the exact local premise in H2, including the actual `MulAction.orbit` cardinalities and the count of all subgroups of a small-orbit soluble group. `PerContainerTransfer C` requires the same-orbit per-container bound only for `n ≥ 1`.

At degree zero, the proof does not use a positive-degree logarithm identity or assume that `g 0` is nonnegative. `subgroup_fin_zero_eq_top` proves that every ambient subgroup is top because every permutation of `Fin 0` is the identity. An explicit constant injection into `PUnit` then proves that the number of soluble ambient subgroups is at most one.

To obtain the required bound by `2^(g 0)`, the source applies `SmallOrbitBound C g` to the bottom subgroup acting on `Fin 0`. Its solubility is proved directly by commutativity, and the orbit-size condition is vacuous. Its subgroup type contains the bottom subgroup, so its finite cardinal is at least one. Consequently the local premise itself gives `1 ≤ 2^(g 0)`. Combining these two inequalities proves the global degree-zero bound.

This argument works for every threshold `C`, even zero, because the domain of points is empty. It preserves the exact quantification of the original target over arbitrary real-valued monotone `g`. If the local premise is inconsistent with a chosen negative `g 0`, that inconsistency is already in the premise; the proof does not silently replace the premise with a stronger sign assumption.

## Conditional target interface and remaining inputs

The principal input is:

```lean
PerContainerTransfer C :=
  ∀ g : ℕ → ℝ, Monotone g → SmallOrbitBound C g →
    ∀ n : ℕ, 1 ≤ n → ∀ i : LabelledIndex n,
      (Nat.card (SameOrbitSubgroups (container n i)) : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + g n)
```

`transfer_with_constant_73 C hper` proves the global bound for every degree. `conditional_target_H2 C hper` then supplies the existential witnesses `C` and `73` in the exact H2-shaped conclusion. It has no `OMA.solution` declaration and does not discharge `PerContainerTransfer C` by an axiom or placeholder.

The independently owned support-split source already exposes the matching literal ambient subtype in `OrbitSupportSplit.count_ambient_same_orbit_of_short_large_generators`. That theorem still takes a suitable short tuple input for the actual large-orbit images, the small-support count, and the order bound. Root is developing the structural order bound, and the auditor owns relabelling the small-support hypothesis. The deep large-orbit tuple theorem remains a substantive independent input. Those components are not copied into this global package, so there is no overlap of ownership or circular dependency.

The global conditional result reduces H2 to that narrower per-container obligation, with the container construction, exact orbit partition condition, finite union, numerical overhead, and zero-degree treatment all supplied as explicit proof bodies.

## Exact dependencies and source provenance

The complete bundle contains each of these bodies once:

- `../resume2-labelled-orbit-containers/LabelledOrbitContainers.lean`, SHA256 `7eacdf8cb79441ead7d62f02d950bd86ab5f39074ee97ed4bb045d0a45caaafd`; independent new-extension review is `../resume2-labelled-orbit-containers-review/REVIEW.json`, SHA256 `40c3446089ffc570317c801240e3372f57d57352c2a183699a783268307a7c59`.
- `../resume2-counting/BoundedOrbitExponent.lean`, SHA256 `13042841c7038cbb93e0c9095e00b519bd7ac0e0360092fda5a036ba40d0dbb9`; independently reviewed after the documented reverse-rewrite correction under `../resume2-exponent-review/REVIEW.json`.
- The two new frozen source components described above.

Only shared initial `import Mathlib` lines and outer whitespace are normalized. The resulting file has one import and remains below the existing helper adapter's source-byte limit. The real-power API patterns are taken from the exact same-repository target reduction, pinned at commit `528f38f78a24a16b211dc1bb4b27fe3e1b376221`, Git blob `6794c43a04cce6cfdead924756ed42efa19fc949`. The copied input has SHA256 `a1dd496150dc4c80083fef30c8eacaaf2383a80ffc4997f309982b26d237e6c5`.

The new elementary APIs were checked only in official documentation for the already-imported Mathlib dependency:

- [Natural factorial basics](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Factorial/Basic.html).
- [Real logarithm basics](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/SpecialFunctions/Log/Basic.html).
- [Real logarithm in a specified base](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/SpecialFunctions/Log/Base.html).

`API_EVIDENCE.json` records the precise signatures and retrieval references. These current documentation pages are not validation against the pinned Mathlib revision. No GitHub source links from those pages were followed, no other project repository was opened, and no remote mutation was made.

## Verification boundary

`check_sources.py` validates the frozen hashes, exact four-body assembly, single import, explicit scopes, declaration counts, delimiter balance, absence of admission/new-axiom/native-execution tokens, unchanged 56-pair and 58-pair request hashes, and equality of the conditional theorem's conclusion with the exact H2 text modulo whitespace. The source scripts do not run Lean or the official checker.

Actual elaboration must still check the dependent `choose` code, subtype projection under the dependent Sigma, finite Pi/Sigma instance inference, natural-to-real casts and sums, standard real-power API elaboration, the `nlinarith` logarithm inequality, and the empty-domain solubility/cardinality proof. These are remaining compiler obligations, not observed compiler failures. The final conditional theorem must remain described as conditional until the separate per-container input, including its large-orbit generation hypothesis, is proved.

## Independent review of frozen source

`/root/live_proof_review` independently read all eleven new global theorem bodies, five arithmetic theorem bodies, both finite-instance proofs, the two definitions, and the two abbreviations. The review rechecked exact dependency assembly and target quantifiers, the dependent-code projection, the exact same-orbit local family, the real Sigma bound and index multiplication, the current official elementary API signatures, arbitrary real offsets, and the zero-degree derivation from the local premise. No correction was requested.

The frozen review is `../resume2-global-count-transfer-review/REVIEW.json`, SHA256 `52d34793e47bd169a44a9678a61bf74e139178721c25f2cc08cd727fdf05348b`; its narrative is `REVIEW.md`, SHA256 `a8086241c03009ca06ae2b8e9acfb57347b088daf9de912aa18eeef83eb69548`. The verdict is `pass_ordinary_mathematics_and_lean_source_review_only`. The record binds all three unchanged source hashes and expressly retains `PerContainerTransfer C` and the unfinished large-orbit input. This metadata update does not change source bytes or either existing helper request. No compiler, kernel, or actual axiom result is inferred from the independent review.
