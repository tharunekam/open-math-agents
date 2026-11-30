# Independent review of the W08 collision-budget draft

Review date: 2026-11-30 UTC. Reviewer: `/root/workspace_recovery`, an independent
agent relative to the original W08 artifact. Scope: complementary read-only review
and new isolated review drafts. No worker branch, CONTROL entry, lease, catalog
target, or upstream submission was changed.

## Finding

**The five conditional arithmetic statements are mathematically valid.** Exact
linear-combination certificates below, together with nonnegativity for the
separate integer bounds, establish all five implications over natural numbers.
Their constants match the inspected source counting expressions. This review
found no mathematical error in those five statements.

**No Lean compiler or official checker was run during this review.** The original
draft remains uncompiled in this evidence packet. Its five `omega` invocations
are syntactically plausible Presburger-arithmetic proofs, but successful tactic
elaboration, kernel acceptance, and an actual axiom report are not inferred from
that observation. New guard and incidence-count files are also uncompiled drafts.

The file does not connect its variables to a planar configuration. It imports
`Mathlib`, declares five numerical implications in namespace `W08`, and has no
Erdos827 target guard, geometric definitions, or proof of the required geometric
hypotheses. That scope is accurately disclosed in its header and owner notes.

## Exact reviewed bytes

Repository: `tharunekam/open-math-agents`.

Source commit: `9022c04362ddea54f83818720ab39cf3251986c7` on
`research/math-fleet/w08`.

| Path relative to the repository | Git blob |
|---|---|
| `research/math-fleet/workers/w08/erdos827/CollisionBudget.lean` | `9bb6440afaf9b962473406ef884e4c22fd0778ea` |
| `research/math-fleet/workers/w08/erdos827/COLLISION_BUDGET.md` | `dbe8dadd6d58f0aab36d90f05a41e33d49b7eb7d` |
| `research/math-fleet/workers/w08/erdos827/check_budget.py` | `491e67ce2cadc00fb7ef922d544b8308a8698277` |
| `research/math-fleet/workers/w08/STATE.json` | `d925cf1162556d7928ac399d794c6457d69f8fd7` |

The Lean source is exactly 1,643 bytes, SHA256
`8581337f2dd89aaa7a3e0b098fecb382eff0f4b4016cc3dbdcfe242b9a25ec22`.
The recovered local copy was checked against both its Git blob and SHA256.

[Pinned source](https://github.com/tharunekam/open-math-agents/blob/9022c04362ddea54f83818720ab39cf3251986c7/research/math-fleet/workers/w08/erdos827/CollisionBudget.lean)
and [context](https://github.com/tharunekam/open-math-agents/blob/9022c04362ddea54f83818720ab39cf3251986c7/research/math-fleet/workers/w08/erdos827/COLLISION_BUDGET.md).

## Universal arithmetic certificates

Write `delta = deficit`. Interpret each natural number as an integer, and define
the nonnegative slacks

```
S = E + 25 d - 389277
C = 22644 - A - delta
R_k = 279720 + EX + k d4 - 2 E - 4 A       (k = 12 or 16)
F = 303030 + EX + 24 d4 + 4 I - 2 E - 6 A
W = 46 d + E1 - 778554
T = 803862 - E1 - 18 delta.
```

The equality hypothesis supplies
`Z = A - 2 d - 2 d22 - 10 d4 = 0`.

The following are exact polynomial identities, not sampled inequalities:

```
EX - 23310 - 21 delta - 50 d22 - (250-k) d4
  = 2 S + R_k + 21 C + 25 Z

EX + 4 I - 45288 - 19 delta - 50 d22 - 226 d4
  = 2 S + F + 19 C + 25 Z

546120 - 41 delta - 46 d22 - 230 d4
  = W + T + 23 C + 23 Z.
```

All coefficients of inequality slacks are nonnegative. These identities prove
`collision_budget16`, `collision_budget12`, `fan_cycle_budget`, and
`pending_weighted_tradeoff` for every assignment satisfying their hypotheses.
The last statement remains conditional on the two supplied `weighted` and `fan`
inequalities; this review does not certify any pending reduction that would
supply them.

For `one_dense_tradeoff`, add
`EX - 23310 - 21 delta - 50 d22 - 238 d4 >= 0` and `31968 - EX >= 0`.
This gives `21 delta + 50 d22 + 238 d4 <= 8658`.
Nonnegativity and integrality then give `d22 <= 173`, because `50*174 = 8700`, and
`d4 <= 36`, because `238*37 = 8806`. Both exceed 8658.

The independent `w08-review-audit.py` verifies these coefficient identities
exactly. It does not import or execute the owner's arithmetic checker or Lean
code. Its recorded exit code is zero; output is `w08-review-audit.json`.

## What the geometry sources do and do not supply

All dependency reads below used the same fork commit as the reviewed draft.

1. `reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R1.lean`, blob
   `e23a6b8d42c153db20905ce35cf8bcd7a39c7c1f`, contains
   `Erdos827Fan.complete_block`. Its hypotheses include general position, four
   distinct vertices in the same set, and three equal-radius faces sharing one
   vertex. Its conclusion supplies the fourth face at that radius. Therefore
   the proposed exclusion of multiplicity pattern `(3,1)` has the right source
   theorem and hypotheses. The geometric center-distinctness argument uses the
   no-four-concyclic part of general position; it must not be dropped.

2. `reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.lean`, blob
   `c4bc6066d8748f3c38ba0e280c4bd90fac92d7f3`, provides
   `Erdos827RefinedGeo.radius_coloring`, including exact equivalence of a color
   and `OnCircleOfRadius` for the set's three-element faces, and the fixed-chord
   fiber cap. These let a future proof transfer geometric closure to a color
   multiplicity identity; arbitrary face colorings alone do not permit that
   transfer.

3. The same file's `OMA.DenseMany.tri_bound` really includes `a in T` in every
   counted flag. Its proof embeds a flag into a block
   `Q × Q.powersetCard 3`, with `Q.card = 4`. The source membership witness
   preserves the flag and its incident vertex, so the block can be restricted
   to `(a,T)` with `a in T`, giving exactly `4*3 = 12` elements instead of 16.
   **This local block-size improvement does not require the geometric exclusion
   of `(3,1)`.** The later replacement of the source's `d3` by `d4` does.
   Separating these obligations permits a useful generic finite-counting lemma
   before the geometry-specific aggregation is complete.

4. The source's `pair_ordered_le` proves a maximum of 34 ordered equal-color
   pairs over each two-element chord, using its 35 completions, fiber cap two,
   and evenness. This matches `666*34 = 22644`. To define `deficit` using natural
   subtraction, a formal integration must first prove each chord's count is at
   most 34, then sum `count + (34-count) = 34` and identify the global pair sum.

5. `proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1.H1.lean`,
   blob `539af7db7a44feb966eea5d1717522efa1acd6d1`, contains
   `OMA.FanCount.vertex_bound4` with the stated local coefficients. Its
   hypotheses also require a selected colliding triangle pair for every clean
   five-set and the no-bad-four-subset condition. The draft does not construct
   these selections, sum the local inequalities, or identify the fan-cycle
   count with the geometric count. Those remain explicit integration work.

The dependency proof bodies were inspected as source; their compiler/axiom
acceptance was not rerun in this review.

### Minimal change to the existing incidence argument

The existing `tri_bound` proof already binds `ag : x.1 ∈ x.2` when unpacking
the original flag. Its witness finishes by putting that same `x` in
`Q ×ˢ Q.powersetCard 3`. To preserve the witness while improving the bound:

1. Replace the union's block by
   `(Q ×ˢ Q.powersetCard 3).filter (fun x => x.1 ∈ x.2)`.
2. Wrap the existing block-membership proof in `Finset.mem_filter.mpr` and use
   the saved `ag` as the second component.
3. Bound each block's cardinality by the new four-set incidence lemma, and
   replace 16 by 12 in the concluding finite sum.

The original `card_biUnion_le` argument needs neither disjoint blocks nor a
new injectivity proof. This yields the same statement with `12*d3` under its
existing edge-fiber hypothesis. The geometric equality `d3=d4` is a subsequent
obligation, using `complete_block` and the exact radius/color correspondence.

## Finite checks and the exact remaining gap

Independent enumeration of all 256 labeled colorings of four faces gives:

| Face multiplicities | Ordered equal-color pairs | Labeled colorings |
|---|---:|---:|
| `(1,1,1,1)` | 0 | 24 |
| `(2,1,1)` | 2 | 144 |
| `(2,2)` | 4 | 36 |
| `(3,1)` | 6 | 48 |
| `(4)` | 12 | 4 |

The claimed local formula holds on the other 208 colorings and fails on every
`(3,1)` coloring: it predicts two ordered pairs instead of six. This shows
precisely why the closure theorem must be used. A complete aggregation must
also establish that every ordered shared-edge pair has exactly one four-set
union, then sum the local identity without duplicate counting.

The arithmetic hypotheses themselves are jointly consistent. For example,

```
E=106227, d=11322, A=22644, d22=0, d4=0,
EX=31968, delta=0, I=3330, E1=257742
```

satisfies every hypothesis of all five lemmas, including the one-dense `EX`
bound. The audit checks all these slacks. This is an **abstract numerical model**,
not a planar configuration and not a counterexample to Erdős 827. It demonstrates
why the five arithmetic lemmas alone cannot finish the contradiction: additional
geometric constraints on the incidence count and radius configuration are needed.

## Handoff and next owner action

A second independent agent, `/root/fractional_bound_review`, checked the exact
source dependencies, the factor-12 membership argument, all five arithmetic
conclusions, and the explicit guard types. It found no remaining mathematical
or statement-matching blocker. The root agent separately reran the arithmetic
audit and matched its saved JSON output, then assembled the hash-pinned source
and final guards successfully. These are source, mathematical, and assembly
checks; none is a Lean compilation.

`w08-CollisionBudget.guards.lean` supplies five explicit universal target types
whose proof terms use `_root_.W08.<name>`, plus axiom-print commands for the source
and guarded declarations. The types are written independently; they do not use
`type_of%` of the source theorem as their own specification.

`w08-build-guard.py` accepts a separately materialized source file, checks both
its exact Git blob and SHA256, and assembles source plus guards into a new scratch
module. It never invokes Lean or a network call and refuses to overwrite an
existing output. The original source need not be duplicated in a published
review packet.

`w08-IncidenceCountDraft.lean` is a small new uncompiled draft proving that a
four-element set has exactly 12 vertex/three-face incidence flags. It uses only
`Mathlib`; its purpose is the generic block-count step, not a catalog submission.
The reviewing agent authored this draft; no separate review of its Lean proof
or successful elaboration is claimed.

The next owner can, under its existing ownership and shared-runtime protocol:

1. Compile the exact source-plus-guard module and inspect its actual axiom list;
   fix any elaboration failure in the worker's normal branch and re-review changed
   bytes. Until then retain `uncompiled` status.
2. Compile or repair the independent incidence-count draft, then adapt the
   existing `tri_bound` witness map to the filtered 12-element incidence blocks.
3. Separately formalize the geometry-specific multiplicity classification and
   the two fiberwise sum identities, retaining all general-position hypotheses.
4. Connect the result to the appropriate rich-radius obligation after checking
   current source, ownership and availability. Do not re-create the already
   recorded one-dense route or claim the universal 37-point target is proved.

This packet is an independent mathematical/source review and reproducible
arithmetic certificate, not a Lean verdict, new catalog closure, or submission.
