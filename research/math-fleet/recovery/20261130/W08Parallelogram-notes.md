# W08 parallelogram exclusion

Date: 2026-11-30 UTC. Complementary work in
`tharunekam/open-math-agents`, isolated from worker branches, leases, and
catalogue claims.

**Compiler status: kernel checked in hosted pass 9.** The exact source
SHA256 `94768b597638332ff5fef817ae1d452ae76ddc4021ffe030456ba30fc7fbf082`
compiled with exit code 0. All seven actual reports were accepted, using only
`propext`, `Classical.choice`, and `Quot.sound`. The successful Lean source
bytes remain unchanged; the full evidence is recorded below.

## Mathematical result

For four distinct points `a,b,c,d` of the original general-position set, assume

```text
a + c = b + d.
```

Then the three faces `abc`, `abd`, and `acd` cannot all lie on circles of the
same radius. In particular, a radius-realizing coloring cannot be `AllEqual`
on all four three-element faces of this parallelogram.

This corrects a tempting but false shortcut: a general parallelogram has two
congruent pairs of face triangles, not four congruent face triangles. A fan
four-cycle is therefore a candidate for the `TwoTwo` class, not the
`AllEqual` class.

### Proof using the existing geometric identity

Suppose the three faces have radius `r`, with centers `o,p,q` for
`abc,abd,acd` respectively. The centers are pairwise distinct: if any two
coincided, the four distinct vertices would lie on one circle, contrary to
the original `NoFourConcyclic` component of general position.

The already exported theorem
`Erdos827Fan.third_face_forces_fourth` supplies the identity

```text
d = a + b + c - (o + o).
```

The parallelogram equation also gives `d = a + c - b`. Subtraction yields
`o + o = b + b`, hence `o = b` in the real plane. Since `b` lies on its
circle, `r = dist b o = 0`. The same circle contains `a`, so
`dist a b = 0`, contradicting `a ≠ b`.

The Lean proof uses the original vector identity and coordinate linear
arithmetic. It introduces no trigonometric formula, replacement circle
predicate, or additional geometric axiom.

## Public interfaces

The file imports:

```lean
import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R1
import W08Multiplicity
```

The first import is the same geometry reduction already needed for
`W08GeometryBridge`; it transitively imports the original R1 module.
No H2 or H3 proof module is imported, avoiding their separate
`OMA.solution` declarations and larger dependency graphs.

The public declarations are:

| Declaration | Scope |
| --- | --- |
| `three_radius_faces_impossible` | Original geometric predicates, six point disequalities, set membership, parallelogram equation, and three same-radius faces imply false. |
| `parallelogram_not_allEqual` | Transfers that contradiction through an explicit exact radius-realization equivalence. |
| `parallelogram_twoTwo` | Under explicit `ThreeClosed` and a local ordered-pair count of at least four, concludes the structural `TwoTwo` predicate. |

The last theorem has the following argument order:

```text
X color gp a b c d m ab ac ad bc bd cd par realizes closed many
```

Here `m` says `{a,b,c,d} ⊆ X`, `par` is `a+c=b+d`,
`realizes` is the original per-triple radius equivalence, `closed` is
`ThreeClosed` for the four-face set, and `many` is its
`4 ≤ OrderedPairCount` bound.

The proof uses the local classification's four alternatives. The lower bound
excludes counts zero and two; the geometric exclusion removes the all-equal
count-twelve alternative; the surviving count-four case supplies `TwoTwo`.

## Source provenance and credits

All reused geometry comes from the fork commit

```text
9022c04362ddea54f83818720ab39cf3251986c7
```

and
[reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R1.lean](https://github.com/tharunekam/open-math-agents/blob/9022c04362ddea54f83818720ab39cf3251986c7/reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R1.lean),
Git blob `e23a6b8d42c153db20905ce35cf8bcd7a39c7c1f`.

The short private `four_not_on_one` proof is reproduced from that file.
The central-reflection theorem is imported in its original form. Source
credits are retained: @bnb9001; fixed-chord geometry and radius coloring by
@ivillar (#4882), reusing @Genbox (#1550).

The existing fan-parallelogram theorem used by the next module is in
[the pinned H2 proof](https://github.com/tharunekam/open-math-agents/blob/9022c04362ddea54f83818720ab39cf3251986c7/proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1.H2.lean),
Git blob `9cf22fba4fa993d5aef5db05692f061aa59cfe4e`.
That theorem and its reflection-based pair lower bound are not re-proved or
imported by this file.

## Guards and verification boundary

Three independently written guards retain all geometric assumptions and
expand the color closure and counting predicates. The `TwoTwo` guard
transports the inner filtered-set cardinalities by extensionality and
membership, so it does not rely on differently synthesized decision
procedures being definitionally equal.

Seven axiom commands cover the original geometric identity, the three new
public lemmas, and the three guards. A successful hosted check must record
the exact source digest, dependency pins, compiler exit status, and actual
axiom output without `sorryAx` or unexpected axioms.

## Connection to the next inequality

Combining this module with a genuine fan four-cycle's parallelogram identity,
its at-least-four local-pair bound, and geometric closure gives the stronger
classification `fan four-cycle ⇒ TwoTwo`.

The separate `W08FanMultiplicity` work owns the incidence aggregation. For
37 points, a four-set has at most 33 external apexes, so that classification
supports `I ≤ 33*d22`. Combining it with the existing conditional rich-radius
budget would give

```text
EX + 82*d22 ≥ 45288 + 19*deficit + 226*d4.
```

This rules out the earlier abstract arithmetic witness with
`EX=31968, d22=d4=deficit=0, I=3330`. This file alone does not yet prove the
fan incidence bound, instantiate all global budget hypotheses, or settle the
multiple-dense-radius residual. It does not duplicate the existing one-dense
certificate or claim a catalogue result.

## Verified hosted pass 9 evidence

The actual successful check is in [run 46364471596](https://github.com/tharunekam/open-math-agents/actions/runs/46364471596),
project commit `90f0e4dcb6653d73914ed422e2546dd99a11acca`.

| Evidence | Exact value |
| --- | --- |
| Source SHA256 | `94768b597638332ff5fef817ae1d452ae76ddc4021ffe030456ba30fc7fbf082` |
| Output `.olean` SHA256 | `c9b208cbfdc909ad01ccef29b80ed573ef7a04c7f14326ce7e824d0ed35949d0` |
| Compiler log SHA256 | `a452fe57dfd5e084c5d8cbd157e7d0e9490e0296035d99e15fc146a378b54f3a` |
| Compiler exit / time | `0` / `6.59` seconds |
| Accepted reports | `7` |
| Module status | `kernel_checked` |
| Artifact archive SHA256 | `ecc9c7e39a1e6f8dcc6ec3c3d923bf088bf95a62e0bf2bedf06eddf5f556695b` |

The exact source, output, and actual log were read and hashed from the
extracted artifact. The preserved check record marks `source_unchanged: true`
and `timed_out: false`. Its warnings concern unused simp arguments and an
extra documentation comment; no error or unapproved dependency occurred.
The imported original geometry/counting sources built successfully and all
six dependency probes passed. Other modules in the same overall run still
failed their own expanded guards, so this success is reported for the exact
Parallelogram module and its tested dependencies only.
