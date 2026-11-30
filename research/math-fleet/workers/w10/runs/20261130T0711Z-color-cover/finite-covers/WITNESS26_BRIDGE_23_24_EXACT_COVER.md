# Exact cover minimum for the bridge at vertices 23 and 24

Start with the frozen repository `G22`. Add vertices 22, 23, and 24
adjacent respectively to `{16,17}`, `{10,11}`, and `{6,8}`. Finally add
vertex 25 adjacent to `{23,24}`. For this exact 26-vertex, 78-edge graph
`B`, the unrestricted independent-cover minimum at palette five is

\[
\tau(B,5)=16.
\]

The base is triangle-free and exactly five-chromatic. Every six-chromatic
clone-and-apex extension using this fixed base therefore has at least
43 vertices. The certificate supplies such a 43-vertex, 227-edge graph.
This closes the third pair-bridge case without improving the earlier
25-vertex base's extension order 42.

This is an ordinary exact finite result. It is not a Lean finite-instance
proof, a global six-chromatic minimum-order theorem, or the asymptotic
`R2.H2` assertion.

## Exact input and portable files

The existing source graph is bound to repository
`tharunekam/open-math-agents`, commit
`d8effeb0081765561a56872267dbde2c8e870aee`, path
`research/math-fleet/workers/w02/runs/20261130T035641Z/remaining_core/next_step/witness_22.json`.
Its blob is `fd32c37c435b28f8ea52cbf240649e74e5f2f4bc` and SHA256 is
`2847e56986c36f86cd714001d418fd760db60e472c6e9f04b678bddee306d22b`.

| File | SHA256 |
|---|---|
| `witness26_23_24_optimum_certificate.json` | `7d97e2bc0c0a6302a46c5aed2bc8a940a664d3f38ba64d3cad7b7511fbb463d5` |
| `witness26_23_24_branch_proof.json.gz` | `79d7b053edcf31d8f432d2988ea76246887b0e9b37457f838f3a93e1f839889c` |
| `verify_integer_cover_optimum_gzip.py` | `df8c96da3ead368d83cd3a7976502f14239ba28cf1737673436976f8886d8f5e` |
| `witness26_23_24_optimum_verified.json` | `4d6758381d725efdc24e35595dbc26e1ef928cb8c78cf3fb50ba1200d38c3a2e` |

Run:

```sh
python verify_integer_cover_optimum_gzip.py \
  witness26_23_24_optimum_certificate.json \
  witness26_23_24_optimum_verified.json
```

The proof trace is 612,730 compressed bytes and 4,973,319 decompressed
bytes. The certificate binds both byte streams by SHA256. The checker
variant adds only standard-library gzip decoding and the decompressed
hash check to the previously frozen integer proof checker; its
mathematical rules are unchanged. No uncompressed trace file is needed.

## Lower bound

Complete include/exclude enumeration yields all 19,073 independent
subsets and exactly 186 maximal independent sets. Every arbitrary
independent cover can be enlarged into this maximal-set universe without
losing any requirement. The certificate retains 1,275 actual proper
five-coloring/apex rows and recomputes every exact support in that universe.
It does not assume that this finite row list contains all colorings.

The proof uses the exact integer branching method established in
`WITNESS26_BRIDGE_22_23_EXACT_COVER_v2.md`. At a state with remaining
budget `s`, let `W` be unmet weighted requirement mass, `d_i` the exact
unmet mass met by item `i`, and `D=max d_i`. A completion uses at most
`sD` mass. A completion containing `i` uses at most `d_i+(s-1)D` mass.
Thus `W>sD` rejects a state, and `d_i+(s-1)D<W` safely removes item `i`.

After these integer exclusions, an empty unmet support is impossible;
more than `s` pairwise disjoint unmet supports are impossible; otherwise
the trace branches on every available member of a literal unmet support,
partitioning completions by their first selected member. The checker
verifies exact branch completeness, reaches every node once, and uses
arbitrary-precision integer arithmetic.

The 103,431-node trace consists of:

| Node kind | Count |
|---|---:|
| Exhaustive branch | 25,271 |
| Empty-support rejection | 54,726 |
| Disjoint-support rejection | 23,072 |
| Weighted rejection | 362 |

There are 6,506,117 certified item exclusions across these states. The
root rejects every family of size at most 15, proving `tau(B,5)>=16`.

The 93 positive integer weights total 13,625,761; maximum initial charge
is 999,999. Their root inequality alone gives only the lower bound 14.
The stronger lower bound 16 comes from the complete integer branch proof,
not from rounding that initial fractional value or from a numerical
optimizer's infeasibility status.

## Matching upper bound

The checker verifies the 16 independent sets and reconstructs the actual
43-vertex extension. The base's explicit five-coloring, a fresh sixth
color on every clone, and an old color on the apex give a proper
six-coloring. A separate complete search rejects all five-colorings in
1,028,968 nodes, with no cutoff. A missed base-coloring/apex requirement
would color each clone by a missing non-apex color and produce precisely
such a five-coloring. Thus the family meets every requirement and
`tau(B,5)<=16`.

The checker also retains the exact source graph, rejects its four-colorings
in 891 complete search nodes, and verifies the augmented base's
five-coloring. Hence both asserted chromatic numbers are exact.

## Completed pair-bridge classification

With the first three added vertices fixed as above, all three possible
two-element neighborhoods of a fourth vertex among `{22,23,24}` are now
resolved, allowing every independent set as a cover member:

| Fourth-vertex neighborhood | Exact `tau(B,5)` | Minimum order of a six-chromatic clone-and-apex extension of that base |
|---|---:|---:|
| `{22,23}` | 16 | 43 |
| `{22,24}` | 16 | 43 |
| `{23,24}` | 16 | 43 |

This classifies these three fixed bases only. It does not address the
triple neighborhood `{22,23,24}`, arbitrary fourth-vertex neighborhoods,
or changes to the old source graph.
