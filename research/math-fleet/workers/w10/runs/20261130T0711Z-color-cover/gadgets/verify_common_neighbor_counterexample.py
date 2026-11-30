"""Verify the common-neighbor strengthening of the C9 counterexample."""
from itertools import combinations
from pathlib import Path
import json

data = json.loads(Path(__file__).with_name("common_neighbor_counterexample.json").read_text())
n = data["input_cycle_order"]
S = set(data["removed_clone_vertices"])
G = [{(v - 1) % n, (v + 1) % n} for v in range(n)]
u = len(G)
assert u == data["common_neighbor"]
G.append(S.copy())
for s in S:
    G[s].add(u)
assert all(u in G[s] for s in S)
assert all(v not in G[s] for s, v in combinations(S, 2))
assert not any(all(v in G[w] for w, v in combinations(triple, 2))
               for triple in combinations(range(len(G)), 3))
T = set(range(len(G))) - S - set().union(*(G[s] for s in S))
assert T == set(data["nonneighbors_outside_removed_set"])
x, y = data["premise_non_one_colorable_edge"]
assert x in T and y in T and y in G[x]
assert data["palette"] - 2 == 1

z = len(G)
assert z == data["new_original"]
H = [row.copy() for row in G] + [S.copy()]
for s in S:
    H[s].add(z)
indices = sorted(set(range(len(G))) - S)
assert indices == data["clone_original_indices"]
families = [G[v] | ({z} if v in T else set()) for v in indices]
assert [sorted(I) for I in families] == data["clone_neighborhoods"]
for I in families:
    assert all(v not in H[w] for w, v in combinations(I, 2))
    clone = len(H)
    H.append(I.copy())
    for v in I:
        H[v].add(clone)
apex = len(H)
assert apex == data["apex"]
H.append(set(range(z + 1, apex)))
for clone in range(z + 1, apex):
    H[clone].add(apex)
assert all(v not in row for v, row in enumerate(H))
assert all(v in H[w] for v, row in enumerate(H) for w in row)
triangles = [triple for triple in combinations(range(len(H)), 3)
             if all(v in H[w] for w, v in combinations(triple, 2))]
assert not triangles
c = data["colors"]
assert len(c) == len(H) and set(c) == set(range(data["palette"]))
assert all(c[v] != c[w] for v, row in enumerate(H) for w in row)
assert n % 2 == 1 and all((v + 1) % n in H[v] for v in range(n))
edges = sum(map(len, H)) // 2
assert len(H) == data["output_vertices"] and edges == data["output_edges"]
print(json.dumps({
    "status": "passed", "ordinary_finite_check": True,
    "input_chromatic_number": 3, "output_chromatic_number": 3,
    "output_vertices": len(H), "output_edges": edges,
    "triangles": len(triangles), "common_neighbor": u,
    "all_clone_neighborhoods_independent": True,
    "nonextension_premise": "T contains edge 5-6 and has no one-coloring",
    "scope": data["scope"]
}, indent=2))
