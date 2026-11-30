# Exact cover minimum for the bridge at vertices 22 and 24

Starting from the frozen repository `G22`, add vertices 22, 23, 24, and
25 with respective neighborhoods `{16,17}`, `{10,11}`, `{6,8}`, and
`{22,24}`. The resulting graph `B` is triangle-free, has 26 vertices and
78 edges, and has chromatic number exactly five. Its unrestricted
independent-cover minimum at palette five is

\[
\tau(B,5)=16.
\]

Thus every six-chromatic clone-and-apex extension using this exact base requires at
least 43 vertices. A 43-vertex, 227-edge, triangle-free six-chromatic
extension is supplied. This bridge does not improve the earlier
25-vertex base's extension order 42.

This is an ordinary exact finite result, not a Lean proof of the finite
instance, a global minimum-order result, or a solution of `R2.H2`.

## Input and portable certificate

The source graph is the existing owner-repository witness at commit
`d8effeb0081765561a56872267dbde2c8e870aee`, path
`research/math-fleet/workers/w02/runs/20261130T035641Z/remaining_core/next_step/witness_22.json`.
Its blob is `fd32c37c435b28f8ea52cbf240649e74e5f2f4bc` and its SHA256 is
`2847e56986c36f86cd714001d418fd760db60e472c6e9f04b678bddee306d22b`.

| File | SHA256 |
|---|---|
| `witness26_22_24_optimum_certificate.json` | `7b8633beeb051b6ac1154bb39117c10a9e3676815c562e267a2239a9061d86ed` |
| `witness26_22_24_branch_proof.json` | `1e925d1cc338f151266b8ef8fefede6bcae42c99fddd3a556210c81a0d4ac9ee` |
| `verify_integer_cover_optimum.py` | `2000b63e8e1b3a4efb2fbe01d1e1ae1894674c3131fdd81e22ba5a0c89e96c91` |
| `witness26_22_24_optimum_verified.json` | `057b6c8e2c130d1ac1ffba65cc9911f24118a6994924acb8223975939561e2f5` |

Run the same frozen standard-library checker as for the first bridge:

```sh
python verify_integer_cover_optimum.py \
  witness26_22_24_optimum_certificate.json \
  witness26_22_24_optimum_verified.json
```

The checker imports no optimizer, discovery history, or proof producer.
The certificate contains only 450 actual proper-coloring/apex rows, all
186 maximal independent sets, literal nonnegative integer weights, the
complete rejection tree, and the matching 16-member independent family.

## Lower-bound proof

The checker enumerates all 19,587 independent subsets and verifies the
complete 186-member maximal-set universe. Every independent family can
be enlarged into that universe without losing any covered requirement.
The 450 retained proper coloring requirements therefore give an exact
finite necessary hitting-set problem for every possible cover.

The branch proof starts with budget 15. It uses the exact integer rule
proved in `WITNESS26_BRIDGE_22_23_EXACT_COVER_v2.md`: if remaining unmet
requirement weight is `W`, each available item's charge is `d_i`, and
`D=max d_i`, no completion of at most `s` items containing `i` is possible
when `d_i+(s-1)D<W`. This safely removes that item. After these removals,
an empty actual support or more than `s` pairwise disjoint actual supports
rejects a state. Otherwise the trace branches on every available item
of an actual unmet support, partitioning completions by their first
selected item in the stated order.

The independent checker verifies all 4,504 nodes: 1,449 branch nodes,
2,324 empty-support leaves, and 731 disjoint-support leaves. It verifies
225,179 exact weighted item exclusions across those states. All branch
children are present and every node is reached exactly once. Thus no
15-member family can meet even this finite set of actual requirements,
so `tau(B,5)>=16`.

There are 88 positively weighted rows, with total initial weight
14,036,913 and maximum initial item charge 999,999. The root weighted
inequality alone gives only 15; the complete integer branch proof is
what strengthens the conclusion to 16. No claim of completeness of the
450 rows as a list of all proper colorings is needed.

## Upper bound and exact chromatic numbers

The checker verifies all 16 listed independent sets and reconstructs
the actual 43-vertex extension. Coloring each clone with a fresh sixth
color and using the supplied proper five-coloring on the base gives
an explicit six-coloring. A separate complete dynamic coloring search
rejects every five-coloring in 992,281 nodes, with no cutoff.

Any base coloring/apex requirement missed by all 16 sets would extend
to a proper five-coloring of this graph by assigning each clone a
missing non-apex color. The complete rejection therefore proves the
universal cover condition and gives `tau(B,5)<=16`.

The frozen `G22` is retained as an induced subgraph. The checker also
rechecks that it is not four-colorable in 891 complete search nodes and
checks the explicit five-coloring of the augmented base. This proves
the asserted exact chromatic numbers without assuming that a search
timeout is a negative result.
