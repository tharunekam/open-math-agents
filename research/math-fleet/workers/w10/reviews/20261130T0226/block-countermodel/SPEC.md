# Symmetric block countermodel: exact specification

This certificate proves a finite **abstract obstruction to an aggregate-counting
inference**. It does not realize the relation by planar points or algebraic
curves, prove the geometric catalog target, or refute that target. The separate
w05 ordinary-source review explains the remaining geometric popularity theorem.

## Construction and conventions

All finite definitions allow arbitrary natural numbers `r` and `k`, including
zero. A block is `(i,b)` in `Fin r × Bool`; its mate is `(i,!b)`. A point is a
block together with an index in `Fin k`. There are `n = 2*r*k` points, and vertices
are ordered pairs of points, so there are `n^2` vertices.

The cell of `(a,b)` is the pair of blocks of `a` and `b`. A cell is active exactly
when its two `Fin r` indices differ. For vertices `v,u`, `Q v u` means the cell
of `v` is active and the cell of `u` is obtained by flipping both Boolean block
coordinates. Indices inside each block are unrestricted.

`common v w` counts common neighbors in the **entire vertex universe**, even
after vertices have been removed from the set of eligible partners. For a set
`Good`, the popularity condition counts `w ∈ Good` with more than `M` common
neighbors. It includes `w = v` when that inequality holds. There are no weights
or identifications of different parameter vertices having identical neighbors.

Both row sums include self. `firstRow (a,b)` sums over vertices `(a,y)`;
`secondRow (a,b)` sums over `(x,b)`. Therefore these are also upper bounds on the
corresponding sums that exclude the original vertex. `directedIncidences` is the
sum of all neighbor-set cardinalities; every orientation is counted separately.

## Verified finite assertions

The namespace is `Research.BlockCountermodel`. The public mathematical API is:

| Result | Exact assertion |
| --- | --- |
| `q_symmetric` | `Q v u ↔ Q u v` |
| `q_swap_coordinates` | `Q (a,b) (x,y) ↔ Q (b,a) (y,x)` |
| `q_exchange_first_endpoint` | `Q (a,b) (x,y) ↔ Q (x,b) (a,y)` |
| `q_exchange_second_endpoint` | `Q (a,b) (x,y) ↔ Q (a,y) (x,b)` |
| `q_four_distinct` | An edge implies all six pairwise endpoint inequalities among `a,b,x,y` |
| `common_card` | Common-neighbor count is `k^2` if `v,w` occupy the same active cell, and zero otherwise |
| `firstRow_eq`, `secondRow_eq` | Each row is `k^3` at active vertices and zero otherwise |
| `directedIncidences_le` | At most `(2*r*k)^2*k^2` directed incidences |
| `good_card_bound` | If `M < k^2` and `Good` has popularity at most `M`, then `Good.card ≤ 4*r*(r-1)*M + 4*r*k^2` |
| `no_half_trimming` | If `4*M < k^2` and `4 ≤ r`, every `Bad` with `2*Bad.card ≤ (2*r*k)^2` leaves a complement that fails popularity `M` |

The cardinality bound uses exactly `4*r*(r-1)` active cells. Each can contain at
most `M` good vertices because all its members, including the original vertex,
share `k^2 > M` common neighbors. The bound also allows every one of the
`4*r*k^2` inactive vertices to remain good. No assumption that a cell remains
nonempty after trimming is needed.

The two within-line exchanges above are the precise endpoint symmetries.
Reversing only `(a,b)` while keeping `(x,y)` fixed is a different operation and
is not asserted.

## Quantifiers and asymptotic obstruction

`arbitrarily_large_obstruction` states: for **every** natural `M` and `N`, there
exist `k,r,n` such that `k ≥ 2`, `k ≥ N`, `r = k^3`, `n = 2*r*k`, and `n ≥ N`.
It packages the exact cardinalities, full-universe common-neighbor formula,
Good-set cardinality bound, strict half-density bound, and failure after every
allowed half-universe deletion. Its partner filters are written explicitly.

The same theorem gives, for every vertex,

```
2*k*firstRow(v)  ≤ n
2*k*secondRow(v) ≤ n
2*k^2*directedIncidences(r,k) ≤ n^3.
```

Thus the row sums divided by `n` are at most `1/(2*k)`, and the directed
incidence count divided by `n^3` is at most `1/(2*k^2)`. Since `k ≥ N` for
arbitrary `N`, these normalized bounds can be made arbitrarily small while a
fixed proposed popularity bound `M` still fails after every deletion of at most
half the universe. The Lean statement uses natural-number inequalities, so it
does not require a real-analysis limit formalization.

The proof uses the explicit choice
`k = 2*(M + N^2 + 1) + N + 2`, `r = k^3`, `n = 2*r*k`.
In particular it has `4*M < k^2` and `r ≥ 4`. These are existence witnesses,
not an optimization of constants.

This disproves deriving uniform popularity from only the listed aggregate
bounds, elementary symmetries, and four-distinct-endpoint condition. An
additional theorem using the actual bounded-degree geometric curve family is
still needed. No planar realization or algebraic degree bound is supplied here.

## Verification and provenance

The self-contained Lean source imports the pinned `Mathlib` aggregate. It
integrates independently developed generic packing and numerical parameter
lemmas from `GenericPopularityBound.lean` and `ParameterBounds.lean`; these are
auxiliaries to this research certificate, not additional catalog solutions.

All checks use the shared runtime lock, `LEAN_NUM_THREADS=1`, and the existing
Lean 4.33.1 environment. No runtime build, dependency download, cache change,
new axiom, `sorry`, `admit`, or native decision procedure is used. The final
verification metadata records exact source hashes, process exits, and the
separate axiom audit. The independent source review is performed by a different
agent on the frozen successful bytes.
