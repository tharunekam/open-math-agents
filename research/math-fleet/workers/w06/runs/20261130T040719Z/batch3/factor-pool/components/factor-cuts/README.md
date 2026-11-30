# Finite degree and large-cut bridge

**Status: three new full Lean proof scripts with literal statement guards; uncompiled.** This packet supplies the combinatorial cut premise between the reviewed H2 degree/density estimates and the checked matching-pool helper. It does not claim a proof of H2 or a new factor theorem.

## Statements

`FleetFactorCuts.matrix_cut_bound` considers finite nonempty balanced sides `X` and `Y`, a real matrix with entries in `[0,1]`, a nonnegative requested factor degree `r`, and an arbitrary real cutoff `h`. Every row and column has mass at least `r + h`. For sets `S,T` larger than `h`, it assumes

\[
r|S||T|\le n\sum_{x\in S,y\in T}a(x,y),\qquad n=|X|=|Y|.
\]

It concludes the factor-cut inequality for every `S,T`:

\[
r(|S|+|T|-n)\le\sum_{x\in S,y\in T}a(x,y).
\]

`FleetFactorCuts.relation_all_cut_of_min_degree_and_large_cut` specializes to the indicator of a relation `R`, with `k : Nat`, and concludes the natural-number inequality

\[
k|S|\le k|V|+|\{(x,y)\in S\times(Y\setminus V):R(x,y)\}|.
\]

Every degree and density premise uses actual finite cardinalities. No all-cut premise is assumed or hidden in a definition.

`FleetFactorCuts.subtype_edge_all_cut_of_min_degree_and_large_cut` writes the same conclusion with the finite edge type `{pair : X × Y // R pair.1 pair.2}` and the literal filtered-edge expression required by `FleetFactorBridge.exists_matching_pool_of_cut`. Its proof gives a bijection from filtered subtype edges to the relation rectangle. Each legal endpoint pair occurs once; the endpoint-pair map is injective by `Subtype.ext`.

## Proof and interface

For a fixed row, mass outside `T` is at most `n - |T|`, because each omitted entry is at most one. The degree bound therefore gives mass inside `T` at least `r + h - (n - |T|)`. Summing over `S` yields

\[
|S|(r+h-(n-|T|))\le e(S,T).
\]

The column argument gives the symmetric inequality. These are exactly the counting premises of the existing `HourlyFactorResearch.cut_arithmetic`. Its cases are nonpositive cut demand, a side of size at most `h`, and two large sides. In the last case, `(n-|S|)(n-|T|) >= 0` gives `n(|S|+|T|-n) <= |S||T|`, so the large-rectangle bound finishes the cut.

The relation proof uses an exact ordered-rectangle indicator sum. It sets `T = univ \ V`, proves the natural cardinal partition identity before casting, and returns to naturals through an additive inequality. No cancellation of truncated natural subtraction is assumed. Empty `S` or `V`, `k = 0`, and zero or negative `h` are permitted. `Nonempty X` supplies a positive common side size.

The checked matching-pool theorem separately requires `k > 0`, balance, nonempty `X`, and injective endpoint pairs. This packet retains balance and nonemptiness, uses the injective subtype representation, and supplies the exact all-cut premise. It does not assert that minimum degree alone produces a pool.

To connect the existing variance-cuts output, use `e(S,T) >= (13*mu/16)|S||T|` and the parameter inequality `k <= (13*mu/16)n`. Multiplication by the two nonnegative cardinalities, followed by multiplication of the density inequality by `n`, gives the large-rectangle premise above. The numerical parameter and actual-graph instantiations remain separate work.

## Provenance

The exact baseline copy is the existing file `research/hourly-lean/erdos743/FactorCutArithmetic.lean` at owner-repository commit `d4fd7122694a8b744bcf2c543981357bc8efb2c6`, Git blob `8d1fd8aa44e173cd67bf18adeb277f98c94abdbe`, SHA-256 `2ccbbaa8d9d5ec0ecff74262f02982f47bc01338d57ff40aa72bb6c0e88d1482`. This 1,745-byte scalar helper was already labelled uncompiled. It is preserved in `FactorCutArithmetic.original.lean`. The standalone source starts with `FactorCutArithmetic.repaired.lean`, which changes only two proof-composition lines: the small-side bounds end at `r*s` or `r*t`, while the summed degree bounds start at `s*r` or `t*r`. Explicit `simpa only [mul_comm s r]` and its `t,r` analogue align these intermediate expressions. `SCALAR_PREFIX_REPAIR.diff` records the exact repair; no statement changed and the owned original remains untouched. This is a reused scalar dependency with proof-script repairs, not new mathematical work or an earlier kernel check.

The matching interface is the unchanged owned source at commit `5819fbacc7926a631dbf771c80e0a55a69333c45`, path `research/math-fleet/workers/w02/runs/20261130T002805Z/verification/FactorRelationBridgeCheck.lean`, Git blob `8e0bb295a8eaffa2b6330f5c8b555d0427422a0b`, SHA-256 `f5a5241901ed106146ae4593b237428bb80ed0c15ea683effc9e7a0b4172b7bf`. This packet neither edits nor recopies that checked helper.

`API_SOURCES.json` binds exact owner-repository examples for finite-sum subtraction, cardinal partition identities, cardinal bijections, positive finite cardinality, and cardinal upper bounds. The product-sum normalization uses `Finset.product_eq_sprod`, as in the independently reviewed incidence repair that passed hosted run `46357744652`. The elementary indicator-cardinality proof uses the same standard `sum_filter` identity and explicit decidability parameter as that incidence helper. These references support API usage; compilation of this new packet remains necessary.

## Verification intake

- `FiniteFactorCuts.append.lean` contains the new work only.
- `FiniteFactorCuts.lean` is the minimally repaired scalar copy, one separator newline, then the append file.
- `FiniteFactorCuts.guard.lean` contains literal copies of the three public statement heads, qualified source applications, and six paired audit prints.
- `verifier-input/source.lean` is identical to the standalone source. Its print-free guard preserves all three guard statements; extraction removes six audit-print lines and one trailing separator blank line.
- `declarations.json` names exactly three new source declarations and three guards. The reused scalar lemma is checked transitively, without being counted again as new work.
- `SOURCE_FREEZE.json` binds the source, guard, provenance, and assembled intake bytes.

No Lean invocation, new hosted run, remote mutation, private-source access, or official catalog submission was performed by the author for this packet. Independent source review and exact compiler evidence remain separate pending steps.
