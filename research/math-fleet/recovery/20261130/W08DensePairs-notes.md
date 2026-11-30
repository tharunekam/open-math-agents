# W08 dense apex-radius pair cap

## Status and scope

This is a finite counting interface in `W08DensePairs.lean`, written for the isolated W08 recovery packet. The minimally repaired source **passed the actual tenth hosted compiler run and all twelve expected axiom checks**. Its first attempt failed at five uses of the scoped `ℝ²` notation; that failure and the precise repair remain recorded below. The checked result is the stated dense-pair upper-bound interface, not a catalogue solution.

The module imports only the generated original R3 reduction:

```lean
import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3
```

It does not import the other draft W08 modules. The original reduction already imports its Mathlib and project geometry dependencies. The hosted dependency preparation builds the pinned R3 module before checking this new interface.

There is **no one-dense hypothesis**. Several distinct dense radii at one apex are allowed, and each contributes separately to the count. The same explicit color argument is used in every definition, theorem, and geometric conversion.

## Exact source provenance

The imported source is [R1.H3.R3 at the pinned project commit](https://github.com/tharunekam/open-math-agents/blob/9022c04362ddea54f83818720ab39cf3251986c7/reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.lean), Git blob `c4bc6066d8748f3c38ba0e280c4bd90fac92d7f3`.

At that exact source, `OMA.DenseMany.ex_vertex_le` takes:

- an arbitrary finite type of vertices, a finite set `X`, and an explicit real-valued triangle color `c`;
- `X.card = 37`;
- the fixed-edge color-class bound
  `∀ B ⊆ X, B.card = 2 → ∀ r, ((X \\ B).filter (fun z => c (insert z B) = r)).card ≤ 2`;
- an apex `a ∈ X`;
- **any** finite radius set `R`;
- the condition that every radius outside `R` has link class size at most 12.

Its conclusion is the per-apex excess at most `864 * R.card`. The original proof uses `fan_le` to bound every link class by 36, then `vertex_fiber` to bound the incident-triangle fiber by 36. Each dense fiber contributes at most `36 * (36 - 12) = 864`. The new module uses this existing theorem directly, rather than assuming or reproving a one-dense specialization.

The original R3 `main` later applies the lemma with a singleton or the empty set under a separate one-dense case split. That later use does not restrict the imported lemma's more general statement.

The geometry predicates in the conversions are the original rooted `Erdos827.OnCircleOfRadius). No replacement predicate or new geometric axiom is introduced.

## Definitions and mathematical proof

For a fixed color function `c`, define the incident triangles
`G_a = {T ∈ X.powersetCard 3 | a ∈ T}`
and the link class
`L(a,r) = {B ∈ (X.erase a).powersetCard 2 | c (insert a B) = r}`.

The source definitions are:

```lean
LinkClass X c a r :=
  ((X.erase a).powersetCard 2).filter (fun B => c (insert a B) = r)

DenseRadii X c a :=
  (((X.powersetCard 3).filter (a ∈ ·)).image c).filter
    (fun r => 13 ≤ (LinkClass X c a r).card)

DensePairCount X c :=
  ∑ a ∈ X, (DenseRadii X c a).card

Excess X c :=
  ∑ a ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)),
    ((((X.powersetCard 3).filter (a ∈ ·)).filter
      (fun q => c q = c g)).card - 12)
```

All counts and subtraction are in `Nat`. In particular, the subtraction by 12 is **inside** the triangle sum.

### Exhaustiveness of the chosen radius set

For `a ∈ X`, the theorem `mem_denseRadii_iff` proves

```lean
r ∈ DenseRadii X c a ↔ 13 ≤ (LinkClass X c a r).card.
```

The forward direction is the filter predicate. For the reverse direction, a link class of size at least 13 is nonempty. Choose a member `B`. Because `B ⊆ X.erase a` and `B.card = 2`, the set `insert a B` is a three-subset of `X` containing `a`. Its color is `r`, so `r` belongs to the finite image used in `DenseRadii`. This is the essential step ensuring that an arbitrary real radius is not silently excluded from the finite count.

Thus an omitted radius has class size at most 12, by the integer alternative `¬ 13 ≤ m → m ≤ 12`. This is `linkClass_le_twelve_of_not_mem`.

### Summation of the per-apex cap

Apply the original `ex_vertex_le` at each `a ∈ X` with `R = DenseRadii X c a` and the preceding thinness theorem. Summing the resulting inequalities gives

```lean
excess_le_densePairCount (X) (c) (hX : X.card = 37) (edges : ...) :
  Excess X c ≤ 864 * DensePairCount X c.
```

Only distributivity of multiplication over the finite sum is used after the per-apex bounds. This proves a cap for an actual finite count, with no unconstrained abstract variable `N`.

`DensePairCount` is a sum of cardinalities of sets of **distinct radii**. A radius repeated on several triangles is counted once at that apex. The same real radius at two distinct apexes gives two different pairs. This is a count of apex-radius pairs, not a count of dense vertices. In particular, 38 pairs on 37 vertices is possible and forces some vertex to have at least two dense radii; it is not itself a contradiction.

## Same-color geometric interface

Every geometric conversion accepts the same explicit `c` and the exact realization equivalence

```lean
realizes :
  ∀ T ⊆ X, T.card = 3 → ∀ r : ℝ,
    c T = r ↔ Erdos827.OnCircleOfRadius T r
```

No fresh existential color choice is made.

`linkClass_eq_geometric` proves

```lean
LinkClass X c a r =
  ((X.erase a).powersetCard 2).filter
    (fun B => Erdos827.OnCircleOfRadius (insert a B) r)
```

for `a ∈ X`, by applying `realizes` to each inserted triangle. Combining this equality with the exhaustive membership theorem gives `mem_denseRadii_iff_geometric`: membership in the finite dense-radius set is exactly the original geometric predicate that at least 13 link pairs have circumradius `r`.

`excess_eq_geometric` proves

```lean
Excess X c =
  ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
      ∃ r : ℝ, Erdos827.OnCircleOfRadius T r ∧
        Erdos827.OnCircleOfRadius U r)).card - 12)
```

For three-subsets `T,U` of `X`, the realization equivalence gives
`c U = c T ↔ ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r`.
Extensional equality of the filtered triangle sets then gives the equality of the excess sums. This conversion needs no cardinality or general-position assumption beyond the explicitly supplied realization equivalence.

The aggregate wrapper can therefore choose a color once from the existing original radius-coloring theorem, retain its realization and edge-cap properties, and compose its lower bound on `W08DensePairs.Excess X c` with `excess_le_densePairCount`.

## Guards and axiom reports

Five independently written guard statements expand all local definitions in their conclusions:

1. `W08DensePairsGuards.dense_membership_exact`;
2. `W08DensePairsGuards.omitted_class_exact`;
3. `W08DensePairsGuards.excess_cap_exact`;
4. `W08DensePairsGuards.geometric_membership_exact`;
5. `W08DensePairsGuards.geometric_excess_exact`.

The guards preserve the original fixed-edge cap, the membership `a ∈ X` where required, the exact threshold 13, the exact factor 864, the same explicit color, and the original rooted circle predicate. The cardinality guard expands both the inner fiber and the finite radius set. Its named-to-expanded transport uses equality of finsets proved by membership, rather than an assumption that independently synthesized decision instances are definitionally equal.

There are twelve expected root-qualified `#print axioms` commands: the imported `OMA.DenseMany.ex_vertex_le`, six public new mathematical theorems, and the five guards. Successful compilation must be accompanied by complete axiom reports for all twelve. Importing a source that contains other target statements is not itself evidence that these helpers use those target statements; the transitive reports are the evidence required.

## Boundaries of the result

This module proves neither a new lower bound for EX nor the final geometric conjecture. It supplies the concrete upper-bound interface that was missing from the arithmetic relaxation. Lower bounds such as 31660 or 32742 require their own stated counting and cycle budgets. This module invokes the original R3 per-vertex bound; the separate hyperbola source and its geometric aggregate application have their own validation records.

No witness is asserted to be a planar configuration. No hypothesis says there is at most one dense radius per apex. No active worker source, lease, CONTROL file, or catalogue target is modified by this module.

## Frozen source

- Source: `W08DensePairs.lean`, 13,465 bytes.
- SHA256: `3dfb17fafa11bad77124231f4c137cc30f43e59d480cbd232a15229477d3d894`.
- Expected root-qualified axiom reports: 12.
- Exact-byte hosted validation: passed in run 46367722865, with all twelve expected reports.

## Actual ninth-run diagnosis and minimal repair

[Run 46364471596](https://github.com/tharunekam/open-math-agents/actions/runs/46364471596) attempted the previous 13,434-byte source, SHA256 `6855a4ca90a083aa7c6b93564d3604413fc5b37d9ef3a473adef1851f6df1334`. The process exited with code 1 after 5.880 seconds and did not time out. Its exact log reports `unexpected token '²'; expected ')'` at lines 100, 117, 128, 253, and 266. Those are the geometric declarations and guards using `ℝ²` outside an open `EuclideanGeometry` notation scope.

The repaired source adds exactly one global `open scoped EuclideanGeometry` line before the first namespace, together with its separating blank line. That scope is already used by the other geometric modules and covers both the mathematical and guard namespaces. Comparing against the actual failed-run source artifact confirms that removing this added scope line reproduces the old source byte for byte. No definition, theorem statement, proof, or axiom-print command changed.

The failed log also contains axiom-print output, including empty axiom lists for declarations affected by parsing errors. Those lines are **not successful proof evidence**: the verifier correctly rejected the module because the Lean process failed. Certification required a new successful process and all twelve expected reports, supplied separately by the tenth run.

The preserved failed log is `hosted/evidence/46364471596/W08DensePairs.log`, SHA256 `4dcf529052c2f019400a27c049aeabefea5ae5cb9d6c5da7ea6b1acacecdf84f`. The failed record binds the unchanged old source to that log and the actual prepared toolchain and geometry environments. Success was not inherited from that run.

## Actual tenth-run success

[Run 46367722865](https://github.com/tharunekam/open-math-agents/actions/runs/46367722865) compiled the exact 13,465-byte repaired source, SHA256 `3dfb17fafa11bad77124231f4c137cc30f43e59d480cbd232a15229477d3d894`, with exit code 0, elapsed 3.977 seconds, no timeout, and `source_unchanged: true`. Its record is `kernel_checked`. The current local source was compared byte for byte with the successful source artifact and is identical.

All twelve expected declarations reported exactly `propext`, `Classical.choice`, and `Quot.sound`; none reported `sorryAx` or another forbidden axiom. This includes the geometric declarations and guards that had failed to parse in the preceding run. The only diagnostic is a nonblocking style warning about the second module docstring.

The checked `.olean` SHA256 is `8203d26badd743ef6320fc45279bc8bb9da0c75b5f1dce5e411d6fafdfc45447`, independently recomputed from the extracted output. The successful log SHA256 is `27970891ae810d8c4148c5de03ba15c051fd262b850526c8fd3519a8345f3584`. Durable evidence is under `hosted/evidence/46367722865/`; its `checks.json` record binds the source, output, log, prepared manifest, toolchain environment, and built geometry environment.

This notes-only success update changes no Lean bytes. It certifies the explicit same-coloring cap and its geometric conversions under their stated hypotheses, and supplies no additional lower bound or unproved geometric premise.

