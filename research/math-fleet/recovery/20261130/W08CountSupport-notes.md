# W08 generic counting support

## Status and purpose

**Kernel checked in hosted pass 10.** All four requested reports passed for
the exact repaired source recorded below. This file adds no claim of a new
combinatorial theorem or a completed geometric aggregate budget. It packages
two existing generic counting results so that the isolated W08 aggregate proof
can use them without importing a complete catalogue proof or a one-dense
specialization.

The companion Lean source is `W08CountSupport.lean`, checked SHA256
`d003387667147d59dae61dc01eacf29ac0259bec73915d8f277728ee5897c632`.
Its sole direct import is
`OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3`.
It imports no local W08 module.

No worker branch, target lease, CONTROL entry, catalogue request, or
`OMA.solution` declaration is changed or added by this extraction.

## Exact provenance

All three project sources are in **tharunekam/open-math-agents**, at commit
`9022c04362ddea54f83818720ab39cf3251986c7`.

| Role | Source path | Git blob |
|---|---|---|
| Generic fan count | `proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1.H1.lean` | `539af7db7a44feb966eea5d1717522efa1acd6d1` |
| Ordered chord deficit | `reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.lean` | `98306d185dc797a0fac07be916e03aae12e897a7` |
| Shared imported counting lemmas | `reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.lean` | `c4bc6066d8748f3c38ba0e280c4bd90fac92d7f3` |

[Fan-count source](https://github.com/tharunekam/open-math-agents/blob/9022c04362ddea54f83818720ab39cf3251986c7/proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1.H1.lean);
[deficit source](https://github.com/tharunekam/open-math-agents/blob/9022c04362ddea54f83818720ab39cf3251986c7/reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.lean);
[R3 source](https://github.com/tharunekam/open-math-agents/blob/9022c04362ddea54f83818720ab39cf3251986c7/reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.lean).

The first source's lines 26–637 are preserved verbatim, from
`namespace OMA.FanCount` through the complete proof of `vertex_bound4`.
This is a 612-line block. The original namespace is then closed explicitly.

The second source's lines 25–53 are preserved verbatim: its namespace and
open/variable declarations, followed by the exact 24-line `adj_upper_def`
lemma. This is a 29-line block including the original namespace context.
That namespace is also closed explicitly.

Credit remains with **@bnb9001**, with the original reused counting work by
**@ivillar (#4882), @Genbox (#1550), Marcus Buffett (#4926), and
@lettucrisp (#25886)**. The blocks retain their original declarations,
predicates, proof text, and signatures. The new content consists of the isolated
import boundary, provenance, expanded target guards, and axiom-report commands.

## Exported integration interface

The principal exported results are:

- `_root_.OMA.FanCount.vertex_bound4`
- `_root_.OMA.DenseManyDef.adj_upper_def`

The fan predicate remains `_root_.OMA.FanCount.cycC`. Its original supporting
lemmas also remain in `OMA.FanCount`: `class_le_four`, `big_le_four`,
`recover`, `no_three`, and `two_middles`.

The R3 import supplies the unchanged `OMA.DenseMany` helpers used by the
aggregate wrapper, including `vertex_bound`, `shadow_budget`, `exchange`,
`card_filter_prod`, `Gv_card`, `pair_ordered_le`, and `ex_vertex_le`.

### Four-cycle local budget

For a type with decidable equality, a 37-element finite set `X`, and a real
coloring `c` of finite subsets, `vertex_bound4` requires the existing
fixed-edge cap:

```lean
∀ B ⊆ X, B.card = 2 → ∀ r,
  ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2
```

For a vertex `a ∈ X`, it accepts a family `Ea` and chosen maps `p,q`.
Every `Y ∈ Ea` must satisfy all of:

- `p Y` and `q Y` are three-subsets of `X`.
- Their colors agree.
- Their intersection is exactly `{a}`.
- Their union is exactly `Y`.

The separate `clean` hypothesis forbids any two distinct equal-color
three-subsets whose union has cardinality four from having that union contained
in a member of `Ea`. These premises are unchanged; the extraction does not
assume that an arbitrary family satisfies them.

Write `G_a` for the three-subsets through `a`. For `g ∈ G_a`, the adjacency
fiber is exactly

```lean
G_a.filter (fun w =>
  a ∈ g ∧ a ∈ w ∧ g ≠ w ∧ c g = c w ∧ (g ∩ w).card = 2)
```

The original result is
`2 * Ea.card + 3 * A_a ≤ S_a + 1260 + 2 * tri_a + 4 * I_a`, where:

- `A_a` sums these adjacency-fiber cardinalities over `g ∈ G_a`.
- `S_a` sums the same-color class cardinality minus one, using natural subtraction.
- `tri_a` counts vertices of this adjacency relation having at least two
  neighbors and having no two distinct neighbors whose intersection has
  cardinality different from two.
- `I_a` counts four-subsets of `X.erase a` satisfying the original `cycC`
  predicate: a cyclic ordering of four labels whose four triangles through
  `a` all have one color.

The surrounding `powersetCard 4` and `erase a` retain four distinct labels
and an external apex. The count is of four-sets, not witnesses or labelings.

### Ordered chord-deficit cap

`adj_upper_def` has only `X.card = 37` and the same fixed-edge cap as
additional hypotheses. It proves
`A + Σ B ∈ X.powersetCard 2, (34 - C_B) ≤ 22644`.

Here `A` is the global ordered count of distinct equal-color three-subsets
with intersection cardinality two. `C_B` is the ordered count of distinct
equal-color three-subsets both containing `B`. The subtraction is in
`Nat`. The original `pair_ordered_le` proves `C_B ≤ 34`, which is used
inside the unchanged proof.

This is the ordered deficit. It must not be silently replaced with the
unordered radius-pair deficit used in some original explanatory prose.

## Guards and validation boundary

The two new guards state all inputs and counted expressions explicitly:

- `W08CountSupportGuards.vertex_bound4_explicit` also expands `cycC` into
  its original existential/color predicate. Its proof transports the fan
  filter with the explicit decision-preserving helper before applying the
  copied theorem. The per-triangle natural subtraction is parenthesized
  inside the sum, exactly as in the original theorem.
- `W08CountSupportGuards.adj_upper_def_explicit` spells out both ordered
  pair families and the natural-number deficit sum.

The guard calls use root-qualified theorem names. The private
`filter_transport` helper takes both `DecidablePred` terms as ordinary
arguments and applies the pinned `Finset.filter_congr`; it captures the
existing decisions before unfolding either predicate. This is the same
transport mechanism that passed the PairAggregation check in pass 9.

There are four requested actual axiom reports: the two principal source
theorems and the two guards. Before publication, the two marked source blocks
were compared against the fetched pinned source and found identical.
The sole import, four report commands, and absence of proof placeholders,
unsafe declarations, or evaluation commands were checked as source text.
These checks do **not** replace Lean elaboration or kernel checking.

The hosted environment compiled the pinned original R3 source together with
the original geometry dependencies. Pass 10 then compiled this exact module,
produced its `.olean`, verified all four actual reports, and preserved the
source hash. The evidence below records that completed check.

## Aggregate wrapper boundary

The aggregate wrapper should use one radius coloring for all counts. It must
still prove the chosen clean-five-set witnesses, the vertex-sum identities and
inequalities, the new coefficient-12 triangle bound, the equality between
color and geometric fan predicates, and the connection to the existing
multiplicity identity.

No one-dense premise is needed for either helper here. The extraction omits
`adj_lower4`, `rainbow4`, the one-dense excess cap, the canonical
`OMA.solution`, and the deep original proof import. It does not itself assert
the global budgets, a dense-count lower bound for a geometric configuration,
or a catalogue solution.


## Actual pass 9 diagnostics and targeted repair

The hosted run [46364471596](https://github.com/tharunekam/open-math-agents/actions/runs/46364471596)
at project commit `90f0e4dcb6653d73914ed422e2546dd99a11acca` compiled the
original three pinned geometry/counting dependencies and accepted all six
dependency probes. It checked CountSupport source SHA256
`a7e6423e2b3dacc2dc643e864a34da4a5fca6deb139d131ca8b9276e6182702b`.
The actual reports for `OMA.FanCount.vertex_bound4`,
`OMA.DenseManyDef.adj_upper_def`, and the deficit guard contained only
`propext`, `Classical.choice`, and `Quot.sound`. The complete module failed
because the local vertex guard remained unresolved; no module acceptance or
usable output is claimed for that source.

The full compiler log identified two precise guard errors:

1. The old `ext`/`simp only` transport left the opaque `cycC` filter membership
   on one side. The repair uses the passed PairAggregation helper with
   explicit ordinary decision arguments, followed by the pointwise logical
   equivalence. It does not request a newly synthesized decision for an
   already elaborated filtered set.
2. The expanded guard's unparenthesized sum body placed the natural `- 1`
   outside the sum. The original theorem sums each class cardinality minus
   one. The repair adds parentheses around that per-triangle subtraction,
   correcting the guard specification to the original statement. No source
   theorem or proof was weakened or changed.

The original mathematical prefix, including both exact source blocks, is
unchanged. The corrected guard and helper subsequently passed the actual
pass 10 check recorded below.
The artifact archive for the diagnostic run has SHA256
`ecc9c7e39a1e6f8dcc6ec3c3d923bf088bf95a62e0bf2bedf06eddf5f556695b`.

## Verified hosted pass 10 evidence

The repaired module passed in [run 46367722865](https://github.com/tharunekam/open-math-agents/actions/runs/46367722865),
project commit `6e80bb367f785c434fd82397cdaf9049ecad1427`.

| Evidence | Exact value |
| --- | --- |
| Source SHA256 | `d003387667147d59dae61dc01eacf29ac0259bec73915d8f277728ee5897c632` |
| Output `.olean` SHA256 | `dbd0af47269de38513d9db5f0cfe8e10ffba8a9adad398dcc4f8385a77c90eab` |
| Compiler log SHA256 | `f5f9f452464dae6b5371b18161ee3a9c59062e073fa96eb6810c8fd00b84c7c8` |
| Compiler exit / time | `0` / `7.288` seconds |
| Accepted reports | `4` |
| Module status | `kernel_checked` |
| Artifact archive SHA256 | `061eec16d3bdd54700cbb64e15b2ea0e467a0a6b7d3f6a262de14d3f68aca642` |

The actual check record, full compiler log, source bytes, and compiled output
were independently read and hashed from the extracted artifact. Every
requested report contains only `propext`, `Classical.choice`, and `Quot.sound`.
The source was unchanged during compilation, no timeout occurred, and the
log contains no error or warning. The successful Lean bytes remain frozen.
The overall run still rejected other modules, so this record certifies this
exact module and its tested dependencies, not all later consumers or the
catalogue conjecture.
