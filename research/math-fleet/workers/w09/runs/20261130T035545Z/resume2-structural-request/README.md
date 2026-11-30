# Structural-helper guard packet — preparation only

This packet prepares four helper guards for the existing verifier in `tharunekam/open-math-agents`. It is not a ready request. All four source contents were independently read back at their exact immutable refs. All four guard commit fields remain `null` pending independent guard review, commit, and exact readback.

## Selected declarations

| Helper | Selected pairs | Required actual source/guard reports |
|---|---:|---:|
| AffineContainer | 31 | 62 |
| FactorizationChoiceBound | 12 | 24 |
| PrimitiveSolubleAffine | 5 | 10 |
| LabelledPartitionCount | 10 | 20 |
| Total | 58 | 116 |

Every selected source name and every guard name is unique across this batch. None of the 58 selected source names overlaps with the current 56-pair request. That current request remains pending; this packet does not claim its chain declarations have compiled or passed an axiom audit.

The factor bundle selects its six dependent-family and six composition theorems. Its thirteen chain theorems remain in the full source and are selected by the current batch. The primitive bundle selects the four `PrimitiveSolubleAction` structural lemmas and its final affine-coordinate theorem. Its preserved affine base is selected once through AffineContainer in this batch. The full original 25-theorem factor guard remains unchanged in `resume2-next-request`.

## Exact guard interfaces

The guards contain complete theorem types and direct root-qualified source applications. Section parameters are explicit, including the proof-used commutativity and transitivity inputs of `orbit_bijective`. Every source-defined type, function, and structure constructor in these types is root-qualified.

The affine-coordinate guard preserves its two nested `letI` structures. The primitive-coordinate guard preserves the existential prime proof, all three `letI` bindings, positive dimension, exact prime-power degree, faithful joint parameters, soluble linear range, and the complete coordinate formula.

The source Coordinates section uses grouped `{V α : Type*}` binders. The primary [Mathlib TypeStar documentation](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Tactic/TypeStar.html) confirms that the grouped variables receive independent universe parameters, so the guards explicitly preserve distinct universes. This documentation check is not compilation against the pinned runtime.

## Source pins

- AffineContainer: `f8b1198b4cd1be622540b0be4e17ca03096a87ad`, source SHA-256 `2e32a88b8546e87a214580c7263017dc5e36875e89cf807843f1adc9667eccdd`.
- FactorizationChoiceBound: `daa7b35c14108e0dac345fe3196d0ed7b057dd4b`, source SHA-256 `6ce928426b1857ce74ad8fd88b9663e7e5bb67d39c1cd766d81135f4dc16870b`.
- PrimitiveSolubleAffine: `daa7b35c14108e0dac345fe3196d0ed7b057dd4b`, source SHA-256 `d81532194c8499f4b465180db840a9d2c404ba6564c1dec43db0a66ad2045205`.
- LabelledPartitionCount: `daa7b35c14108e0dac345fe3196d0ed7b057dd4b`, source SHA-256 `23fe60aef00f829c01d5b495ce550e08f495e70aeced28cd595e0db1323db2c4`.

`IMMUTABLE_SOURCE_READBACK.json` records all four exact commit/path/blob/content comparisons. Git file modes still need the unchanged adapter's Git-tree validation. Frozen source-review hashes and paths are recorded in `PREPARATION_PREFLIGHT.json`; that file does not invent remote commit refs for the review records.

## Validation already performed

The exact unchanged adapter's source/guard policy and assembly functions passed for all four helpers. `GUARD_PREFLIGHT.json` records all expanded types, hashes, direct applications, selected names, and assembled hashes. `PREPARATION_PREFLIGHT.json` records bound source refs, frozen source-review identities, size/cap checks, and the remaining null guard commits.

`request.template.json` uses the actual request field layout but deliberately fails full adapter schema validation with `invalid commit`. No fabricated commit or placeholder SHA was used to obtain a pass. The other schema fields and size limits were checked directly. Full adapter acceptance must be rerun only after actual immutable guard refs are supplied.

`GUARD_PREFLIGHT.json` is the historical guard-freeze snapshot from before the newly supplied affine commit was bound. Its source-binding-pending flag is superseded by `IMMUTABLE_SOURCE_READBACK.json` and `PREPARATION_PREFLIGHT.json`; its guard bytes and type records remain current.

## Remaining steps

Independent review must compare all selected guard types with the exact source declarations. After the guards are committed and read back, bind their real commit refs in a separate final request, rerun the complete unchanged adapter preflight, and obtain independent final binding review. Any later request-only proposal must use the live w10 owner's current base and one-commit push contract. This preparation does not perform or authorize a merge or execution.

The current 56-pair request, its manifest, the old helper packets, and the full 25-pair factor guard were not edited. No workflow, verifier, policy, dependency, or source was modified. No Lean compilation, kernel result, or actual axiom report is claimed.
