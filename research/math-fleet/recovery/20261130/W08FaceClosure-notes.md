# W08 face-completion interface

Date: 2026-11-30 UTC. Status: **the repaired source passed the actual eighth hosted compiler run and all five expected axiom checks**. This is a complementary interface between the existing canonical geometric completion theorem and the generic four-face multiplicity module. It is not a catalogue result, submission, new geometric assumption, or claim that the Erdős 827 target is solved.

## Statements and exact assumptions

`W08FaceClosure.lean` imports `Mathlib` and the sibling module `W08Multiplicity`. It proves:

1. `four_faces`: for four pairwise distinct vertices, the three-element subsets of their four-set are exactly `abc`, `abd`, `acd`, and `bcd`.
2. `threeClosed_of_canonical_completion`: canonical equal-color completion for all four distinct vertices of the ambient finite set implies `W08Multiplicity.ThreeClosed (Q.powersetCard 3) color` for every `Q ⊆ X` with `Q.card = 4`.
3. `threeClosed_of_realized_completion`: the same conclusion follows from a realization equivalence `color T = r ↔ OnRadius T r` for every three-element subset of `X`, together with canonical completion for that realization predicate.
4. Two independently expanded statement guards, with all face-membership, pairwise-distinctness, color-equality, and ambient-containment hypotheses written out.

The color type is arbitrary. `OnRadius` is an explicit theorem parameter; it is not an axiom, definition of a new geometry, or assertion that arbitrary colorings satisfy completion. In the actual application it must be instantiated by the existing `Erdos827.OnCircleOfRadius` and justified by the pinned geometric theorems.

## Finite proof and permutation bookkeeping

For a three-subset `T` of a four-set `Q`, `Q \\ T` has cardinality one. Its unique element `v` lies in `Q` and is not in `T`. Thus `T ⊆ Q.erase v`; both sides have cardinality three, giving equality. Naming the four vertices of `Q` now proves the complete four-face enumeration without assuming the selected faces already have a useful order.

Name these four faces `F1 = abc`, `F2 = abd`, `F3 = acd`, `F4 = bcd`. There are exactly four unordered ways to select three of them. Canonical completion applies using the following vertex orders:

| Selected faces | Common vertex | Canonical vertex order | Completed face |
|---|---|---|---|
| F1, F2, F3 | a | (a,b,c,d) | F4 |
| F1, F2, F4 | b | (b,a,c,d) | F3 |
| F1, F3, F4 | c | (c,a,b,d) | F2 |
| F2, F3, F4 | d | (d,a,b,c) | F1 |

The Lean source supplies each permuted ambient-containment proof and all six required disequalities. The original draft tried to identify the displayed faces by insertion and pair commutativity. The actual seventh hosted run showed that this normalization did not put the two sides into the same order. The repaired source instead proves each required four-vertex carrier equality by finite-set extensionality, and proves explicit three-vertex swap and rotation equalities by expanding membership into a disjunction. Directed rewrites with the specifically instantiated equalities transport each canonical completion rule to its target. It does not depend on a global orientation of commutativity rules.

The same run left three forward face-enumeration cases unresolved after erasing a vertex. Each of the four cases now proves the exact equality between `T` and its remaining triple by extensionality, `mem_erase`, and finite membership logic, then uses that equality to establish membership in the enumerated face set. The reverse enumeration proof is unchanged. A finite membership split proves the universal, arbitrary-order closure statement. Repeated faces are excluded by the three explicit face-disequality hypotheses. The fourth face has the common color by completion; any previously selected face already has it.

The realization adapter chooses `r = color abc`. The first face realizes `r` by reflexivity; the other two do so using the symmetric versions of the two given color equalities. Completion gives `OnRadius bcd r`, and the reverse direction of the realization equivalence gives `color bcd = r`. Its symmetry is exactly the canonical color-completion conclusion. Every use of the equivalence supplies both containment in `X` and cardinality three.

## Exact pinned geometric instantiation

All project sources below are from `tharunekam/open-math-agents` at worker checkpoint `9022c04362ddea54f83818720ab39cf3251986c7`.

- `reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R1.lean`, Git blob `e23a6b8d42c153db20905ce35cf8bcd7a39c7c1f`, exports `Erdos827Fan.complete_block`.
- `reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.lean`, Git blob `c4bc6066d8748f3c38ba0e280c4bd90fac92d7f3`, exports `Erdos827RefinedGeo.radius_coloring`.
- Mathlib is pinned at `0df444a360eaa60ab8c11dca51a86af692955474`. The inspected `Mathlib/Data/Finset/Powerset.lean` has blob `75086695fa134b75fb5b72423b793e7b0f14565d`.

The repository's `tools/check.sh` copies reduction sources into generated module names by replacing nonalphanumeric identifier characters with underscores. The exact generated imports are:

```lean
import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R1
import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3
import W08Multiplicity
import W08FaceClosure
```

After those generated modules are prepared, the intended geometric instantiation is the following uncompiled adapter sketch. The existing `gp` hypothesis is indispensable:

```lean
open Erdos827 EuclideanGeometry Finset

-- Given X, Q : Finset ℝ², gp : InGeneralPosition (X : Set ℝ²),
-- hQ : Q.card = 4, and hQX : Q ⊆ X:
obtain ⟨color, realizes, edges⟩ := Erdos827RefinedGeo.radius_coloring X gp
have closed : W08Multiplicity.ThreeClosed (Q.powersetCard 3) color := by
  apply W08FaceClosure.threeClosed_of_realized_completion
    X Q color Erdos827.OnCircleOfRadius hQ hQX realizes
  intro a b c d m ab ac ad bc bd cd r hABC hABD hACD
  exact Erdos827Fan.complete_block gp m ab ac ad bc bd cd hABC hABD hACD
```

This supplies the missing closure input to `W08Multiplicity.local_count_identity`, `six_le_iff_all_equal`, and their aggregate use. The face cardinality is `choose 4 3 = 4` by `Finset.card_powersetCard`. The `edges` result remains available for the separately verified coefficient-12 incidence bound.

## Import and axiom boundaries

The generic file created here needs no generated geometry module. It needs an `.olean` for `W08Multiplicity` on the Lean import path. Multiplicity source SHA256 `07e7e745b705c852c1060d4e304783da5d6cdb32c58c5d144fa5fb6d3e1fb6c5` passed the actual seventh hosted run with all eight expected axiom reports. Its checked output has SHA256 `cf50d22e3a0374833c55587750392f26f30dac9d6e0471314fb93b3b4808baf6`. That successful dependency check enabled the first actual FaceClosure compiler diagnostics. The repaired FaceClosure module then passed its own compilation and axiom checks in the eighth run, as recorded below.

The exact generated geometry imports above import their parent reduction, which imports `FormalConjectures.ErdosProblems.«827»`. That dependency file contains unrelated placeholder-backed target theorems alongside genuine definitions. Importing a module does not by itself make every theorem depend on those placeholders. A future geometry-adapter check must nevertheless inspect the actual `#print axioms` output of `Erdos827Fan.complete_block`, `Erdos827RefinedGeo.radius_coloring`, and the adapter and its independent guard. It must reject forbidden dependencies instead of treating import success as evidence.

The current helper workflow prepares the pinned `OMAReductions` geometry sources after its foundation stage succeeds, with the additional pinned R3 reduction enabled by the counting flag. The generic module itself still imports neither geometry reduction. The adapter sketch above is not claimed to compile as a standalone declaration; the separate geometric bridge has its own source and expanded guards.

## Validation record

Five root-qualified axiom-print commands are included: the three public mathematical declarations and both explicit guards. Earlier hosted attempts blocked this module because its multiplicity dependency failed. [Run 46361402765](https://github.com/tharunekam/open-math-agents/actions/runs/46361402765) checked source SHA256 `6ac1c43ba70db4da4718f877d334363f852ee3f81bb4c20195acde16c7acf0a8` after Multiplicity passed. The complete FaceClosure log reports three unresolved erase cases at line55, one completion-rule type mismatch at line97, and two permuted ambient-containment type mismatches at lines101 and104. The error-recovery axiom reports contained `sorryAx`, so the verifier correctly rejected the module. The log reports no error in `closed_of_four_rules` or the realization adapter.

The repair changes only the two diagnosed proof blocks. Every public theorem and guard statement is unchanged; the four-rule helper and realization adapter are unchanged. Current frozen source: 10,067 bytes, SHA256 `2705f3afcc9f8eb252525f17f7a724765e1b5b3c7cbc563bdc8545229df55076`, with five expected root-qualified axiom reports. No worker branch, active lease, CONTROL record, reduction, catalogue entry, or previously successful helper was modified.

[Run 46362655913](https://github.com/tharunekam/open-math-agents/actions/runs/46362655913) compiled those exact repaired source bytes successfully: exit code 0, elapsed 10.595 seconds, no timeout, and `source_unchanged: true`. The record is `kernel_checked`; its output `.olean` has SHA256 `883ef48f15eb0844376cedd5cb985dc1a38f0651c2ab74dbd8612e357aa2d1e8`. All five expected declarations reported exactly the permitted axiom set `propext`, `Classical.choice`, and `Quot.sound`; none reported `sorryAx` or another forbidden axiom. The sole diagnostic was an unused-section-variable linter warning for the private four-rule helper.

The verified run artifact ZIP has SHA256 `cf56be1ce0cd692227912198fc71d0f81ba16b274c3fb7851530a836a0f63a3b`. Durable records are under `hosted/evidence/46362655913/`; the FaceClosure log SHA256 is `f80e9545d99500d5c5dd9c8a7dad069efa52307cbe8fe3560b5deaebb0337abd`. Its `checks.json` record binds the source, output, log, prepared manifest, and toolchain environment. The earlier seventh-run failure remains part of the historical validation record; it does not describe the checked repaired source. This notes update changes no Lean source bytes.
