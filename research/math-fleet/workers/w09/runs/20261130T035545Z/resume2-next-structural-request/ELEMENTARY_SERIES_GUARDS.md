# Elementary normal-series guard packet

## Scope and status

These two fragments guard the exact frozen source
`resume2-elementary-series/ElementaryNormalSeries.lean`, SHA256
`323239183d7a315301f24a8db30919d58999d9ac18f44465d1c09351085d1869`.
The source is unchanged. Its independent source review is
`resume2-elementary-series-review/REVIEW.json`, SHA256
`f8a6080bacc92a0b42de16fb957061e74426ca2c325ec76f1fca36b1d6c1a3f3`.

This packet contains explicit type guards, declaration arrays, reproducible
textual interface/policy checks, and uncompiled assembled files. It creates no
request, commit binding, remote action, or compiler/axiom success claim. The
guard author is `/root/counting_formalization`; independent guard review is
assigned to `/root` and remains a separate step.

| Fragment | Public declarations | Required source/guard reports | Guard namespace |
| --- | ---: | ---: | --- |
| `guards/ElementaryNormalSeries.theorems.guard.lean` | 31 theorems | 62 | `OMA.Research.ElementaryNormalSeries.TheoremGuards` |
| `guards/ElementaryNormalSeries.definitions.guard.lean` | 11 definitions | 22 | `OMA.Research.ElementaryNormalSeries.DefinitionGuards` |

The theorem fragment includes the source's three exact dependency theorems:
`LargeOrbitTransport.normal_comap_explicit`,
`LargeOrbitTransport.comap_top_eq_top`, and
`PrimitiveSolubleAction.exists_normal_elem_abelian`. The remaining 28 are the
new elementary-series theorems. The definition fragment covers every explicit
constructive definition; the structure and inductive-family declarations are
not counted as additional requested helper pairs.

Each helper is below the unchanged 32-pair cap. Across these two helpers all 84
requested source/guard report names are distinct. The supplied declaration
arrays name the exact source and guard constants, including flattened guard
names for the nested `Chain` and `ElementaryLayer` declarations.

## Full-type decisions

Every guard has its expected type written explicitly. No type is obtained from
an inferred alias, `typeof`, or a new assumption. All referenced project types,
definitions, theorems, and layer field projections are root-qualified.

The source's inherited parameters are expanded into each guard declaration.
The ambient group and target group use independent universes `u` and `v`.
`primeTorsionModule` has only its own additive group, prime-field, and torsion
inputs; it receives no ambient multiplicative group parameter. Arithmetic
theorems receive no irrelevant group parameters.

The canonical normal structure in the result types of
`ElementaryLayer.factor_commutative` and `ElementaryLayer.factor_power` is
preserved as an explicit `letI`, using the original root-qualified
`ElementaryLayer.factor_normal layer` proof. Neither type is silently replaced
by one using an arbitrary externally supplied normality instance.

`primeDimension` and `ElementaryLayer.factorDimension` are Nat-valued
noncomputable definitions without a `Finite` premise. The guards preserve that
interface. Their canonical normal, prime, commutative-group, and prime-field
module structures remain inside the exact original definitions, which the
guard aliases call directly. The finiteness premises occur only where the
source actually requires them, including the cardinal/rank equality theorems
and `layerOfElementaryNormal`.

The constructive aliases are named `def` declarations because their result
types carry data. The three source definitions marked `noncomputable` retain
that marker. `Chain.concat` returns exactly the indices `(b + a, s * r)`.
`Chain.pullback` maps a chain over `B` to the comapped endpoints over `G` while
retaining both `d` and `q`.

## Reproducible preparation

Run `python3 check_series_guards.py` from any working directory. The script
resolves paths relative to itself and performs no Lean or network invocation.
It verifies the frozen source hash, uses the unchanged reviewed adapter for
pure source/guard policy and assembly checks, and writes the declaration arrays,
audit commands, and assembled files.

Its header parser retains the nested `letI` assignments in the two quotient
theorem types. An explicit inherited-binder table expands each source header.
After root-qualification, field-projection notation, universe spelling, and
whitespace normalization, all 42 expanded source headers match their guards.
The exact normalized header hashes and the inherited binder for every
declaration are recorded in `ELEMENTARY_SERIES_GUARD_CHECK.json`.

The parser and normalization are a source-comparison check, not a Lean type
checker. Independent review and actual pinned compiler/axiom checks remain
necessary. The adapter snapshot used locally has SHA256
`e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf`;
no adapter, policy, runtime pin, limit, or existing request was modified.

The final batch's commit/path bindings, verification key, full four-helper
limits, independent final readback, and activation belong to the coordinator's
later request assembly. This packet contributes the 31-pair and 11-pair helper
components without changing the active 57-pair repair request.
