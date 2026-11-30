# Symmetric block countermodel: research certificate

This finite construction shows that the overlap-row and total-incidence bounds below, even together with the stated symmetries and endpoint restrictions, do not imply the uniform popularity conclusion used in the w05 research route. It is an abstract combinatorial result. **It supplies no geometric realization, no counterexample to geometric H1, and no catalog closure, submission, or mathematical novelty claim.**

The implementation is [SymmetricBlockCountermodel.lean](SymmetricBlockCountermodel.lean), in namespace `Research.BlockCountermodel`. The complete source passed Lean, a separate axiom audit, and an independent run with 15 root-qualified statement guards. Its frozen SHA256 is `69d015330a6a4dd2e1b1d1fcdf26329fd904118eb6eb81de72adeabae2289f21`. The [verification index](VERIFICATION.json) binds the source, toolchain, author evidence, and independent review.

## Exact finite construction

For natural numbers `r,k`, let

\[
I=\operatorname{Fin}(r)\times\operatorname{Bool},\qquad
S=I\times\operatorname{Fin}(k),\qquad V=S\times S,\qquad n=2rk.
\]

The involution `flip` changes only the Boolean coordinate of a label in `I`. For a vertex `v=(a,b)`, `cell v` is the ordered pair of labels of `a,b`. A cell is **active** exactly when those labels have different underlying `Fin r` indices. Define

\[
Q(v,u)\iff \operatorname{Active}(\operatorname{cell}(v))
\ \land\ \operatorname{cell}(u)=\operatorname{flipCell}(\operatorname{cell}(v)).
\]

Thus each active cell is joined completely to its flipped cell; inactive vertices are isolated. The source proves symmetry, simultaneous coordinate exchange, and exchange of the endpoints of either of the two coordinate pairs. An edge has four pairwise distinct points (`q_four_distinct`), so loops and edges incident to a diagonal vertex are excluded. These are combinatorial identities, not claims that the coordinate pairs define actual lines.

Write `C(v,w)` for the number of common `Q`-neighbors in **all of `V`**. The source establishes:

| Quantity | Formula or bound | Main declaration |
|---|---|---|
| Points | `|S| = n = 2rk` | `point_card` |
| Vertices | `|V| = n²` | `vertex_card` |
| Inactive cells | `4r` | `inactiveCell_card` |
| Active cells | `4r(r−1)` | `activeCell_card` |
| Inactive vertices | `4rk²` | `inactiveVertex_card` |
| Degree of active / inactive vertex | `k²` / `0` | `neighbors_card_of_active`, `neighbors_eq_empty_of_inactive` |
| Common-neighbor count | `k²` for the same active cell; `0` otherwise | `common_card` |
| Either coordinate overlap row | `k³` at active vertices; `0` otherwise | `firstRow_eq`, `secondRow_eq` |
| Directed incidence total `D = Σᵥ |neighbors(v)|` | `D ≤ n²k²` | `directedIncidences_le` |

Every cell has `k²` vertices by its two independent `Fin k` coordinates. The natural-number formulas cover empty types as well; the normalized ratios below assume `k>0` and `r=k³`.

## Popularity semantics and the active-cell bound

`PopularityBound M Good` means exactly

\[
\forall v\in Good,\quad
\bigl|\{w\in Good:M<C(v,w)\}\bigr|\le M.
\]

**Partners `w` lie in `Good`; common neighbors lie in the full, untrimmed `V`; `w=v` is counted when it meets the threshold.** The same natural number `M` is both the strict overlap threshold and the allowed partner count. This matches the filter semantics of the [pinned geometric comparison target](../w05-independent-review/exact-reduction.lean), whose extra geometric hypotheses are absent from this construction.

If `M<k²`, every active cell contains at most `M` good vertices: choose any good vertex in that cell, and every good vertex of the same cell, including itself, is a counted partner. Summing these capacities and allowing every inactive vertex gives

\[
|Good|\le4r(r-1)M+4rk^2.
\]

This is `good_card_bound`. Its generic finite-partition dependency, `card_le_active_cells_mul_add_inactive`, is also available separately in [GenericPopularityBound.lean](GenericPopularityBound.lean). It assumes neither symmetry nor geometry. Removing vertices from the partner domain never removes them from the common-neighbor domain.

## The family `r=k³` and failure of half trimming

Both formal overlap rows include the identical partner:

\[
R_1(a,b)=\sum_{b'\in S}C((a,b),(a,b')),\qquad
R_2(a,b)=\sum_{a'\in S}C((a,b),(a',b)).
\]

Consequently the proved upper bounds also apply to rows that omit self. With `r=k³` and `n=2k⁴`, `scaled_aggregate_bounds` proves the integer inequalities

\[
2kR_1(v)\le n,\qquad 2kR_2(v)\le n,\qquad 2k^2D\le n^3.
\]

For positive `k`, ordinary division gives `Rᵢ(v)/n ≤ 1/(2k)` and `D/n³ ≤ 1/(2k²)`. These normalized bounds become arbitrarily small. This is an interpretation of the finite inequalities; no analytic limit theorem is asserted by the Lean source.

The packing bound also gives

\[
\frac{|Good|}{n^2}\le
\left(1-\frac1r\right)\frac{M}{k^2}+\frac1r
\le\frac{M}{k^2}+\frac1{k^3}.
\]

The precise finite strictness lemma is `packing_lt_half`: if `4M<k²` and `4≤r`, the packing bound implies `2|Good|<n²`. Therefore `no_half_trimming` proves that every `Bad⊆V` with `2|Bad|≤n²` leaves a complement that fails `PopularityBound M`.

`arbitrarily_large_obstruction M N` combines the construction and inequalities for **every** proposed `M,N`, with `k≥2`, `k≥N`, and `n≥N`. Its proof obtains explicit parameters from `obstruction_parameters (M+N²) N`, whose witness is `k=2(M+N²+1)+N+2`, `r=k³`, and `n=2rk`.

Hence small coordinate-row sums and small total incidence, even with the listed symmetries and distinctness properties, cannot by themselves justify a uniform popularity bound after deleting at most half the vertices. A successful geometric argument must supply additional structure. The [source review](../w05-independent-review/EXPLANATION.md) identifies a parameter-multiplicity popularity theorem for the actual curve family as a still-missing input; this certificate does not prove it.

## Reproduction and evidence status

The provisioned environment is pinned to Lean **4.33.1**, Lean commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, and formal-conjectures host commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The manifest and actual Mathlib checkout agree. With the existing dependencies available, the compiler reproduction command is:

```bash
source /workspace/scratch/4b675341ef51/lean-runtime/env.sh
export LEAN_NUM_THREADS=1
cd /workspace/scratch/4b675341ef51/lean-runtime/formal-conjectures
bash /workspace/scratch/4b675341ef51/parallel-system/tools/runtime_lock.sh \
  shared /workspace/scratch/4b675341ef51/lean-runtime -- \
  lake env lean \
  /workspace/scratch/4b675341ef51/progress/continue-20261130T0226/block-countermodel/SymmetricBlockCountermodel.lean
```

Use the shared lock for this pure check; do not replace it with a build or dependency update. The wrapper is invoked through `bash`. No completed checks were rerun to prepare this document.

| Evidence | Verified outcome |
|---|---|
| Final combined source | 20,226 bytes; frozen SHA256 above; unchanged before and after both audit runs |
| Author compiler and axiom audit | Exit 0; [metadata](SymmetricBlockCountermodel.verification.json), [axiom log](SymmetricBlockCountermodel.axioms.log) |
| Independent statement guards and kernel run | 15 root-qualified guards; exit 0 on the first invocation; [metadata](../block-countermodel-review/independent-kernel-check.json), [log](../block-countermodel-review/independent-kernel-check.log) |
| Independent source and mathematical review | Passed on the same frozen bytes; [review record](../block-countermodel-review/REVIEW.md) |
| Generic counting helper | Accepted by Lean; [log](GenericPopularityBound.check.log), [metadata](GenericPopularityBound.verification.json) |
| Numerical parameter helper | Accepted by Lean; [log](parameter-bounds-check.log), [metadata](parameter-bounds-check.json) |

Both final audits permit only `propext`, `Classical.choice`, and `Quot.sound`; no additional axiom or `sorryAx` occurs. The reviewer checked the full-universe neighbor domain, self-inclusive partners, all quantifiers, and the exact finite inequalities. No additional Lean run was performed merely to assemble this documentation. This is kernel-checked research; the catalog-specific official submission checker was not invoked because the artifact is not a catalog proof.

## Provenance and scope

The comparison target is `Erdos101.erdos_101.R1.H2.R1.H1.R2.H1`, declaration `OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2.H1`, from `reductions/Erdos101.erdos_101.R1.H2.R1.H1.R2.lean`. Its [local exact source](../w05-independent-review/exact-reduction.lean) has Git blob `b2be563e833e0ab1756ce8efc9a33f92f3b3a287` and SHA256 `04419cf4e0939b768258969e6ea2296e7c99c3cdc57ff3a40d929cfc95c7e0ea`.

The motivation is the [w05 research review](../ready-handoffs/w05-REVIEW.md), originally `research/math-fleet/workers/w05/runs/20261130T021902Z/REVIEW.md` at commit `019ccd192f87b709a42638293553764d52ee88f9`. Its [independent review](../w05-independent-review/EXPLANATION.md) and [source metadata](../w05-independent-review/source-review.json) distinguish the earlier construction from the stronger symmetric construction formalized here. The latter has a separate [independent review record](../block-countermodel-review/REVIEW.md).

No points in the real plane, collinearity witnesses, irreducible bounded-degree curve, or geometric realization are constructed. The geometric target and its parent problem remain outside this certificate's conclusion. No catalog obligation is closed, and no upstream submission, acceptance, or novelty assessment is claimed.
