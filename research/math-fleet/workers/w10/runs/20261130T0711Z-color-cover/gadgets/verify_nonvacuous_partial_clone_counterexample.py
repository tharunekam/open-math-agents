"""Check the nonvacuous k=4 counterexample from exact finite data."""
from itertools import combinations, product
from pathlib import Path
import json

data = json.loads(Path(__file__).with_name("NONVACUOUS_PARTIAL_CLONE_COUNTEREXAMPLE.json").read_text())
G = [set() for _ in range(12)]
for i in range(5):
    for j in ((i - 1) % 5, (i + 1) % 5):
        G[i].add(j)
        G[5 + i].add(j)
        G[j].add(5 + i)
    G[5 + i].add(10)
    G[10].add(5 + i)
for v in (5, 6):
    G[11].add(v)
    G[v].add(11)
edges = [[u, v] for u, row in enumerate(G) for v in sorted(row) if u < v]
assert edges == data["input_edges"] and len(edges) == 22
S = set(data["S"])
assert S == {2, 7}
assert all(v not in G[u] for u, v in combinations(S, 2))
common = set.intersection(*(G[v] for v in S))
assert common == {1, 3} == set(data["common_neighbors"])
T = set(range(12)) - S - set().union(*(G[v] for v in S))
assert T == {0, 4, 5, 9, 11} == set(data["T"])
path = [9, 0, 4, 5, 11]
assert {tuple(sorted((u, v))) for u in T for v in G[u] if v in T} == {
    tuple(sorted((u, v))) for u, v in zip(path, path[1:])}
assert not any(all(v in G[u] for u, v in combinations(triple, 2))
               for triple in combinations(range(12), 3))
input_colors = data["input_coloring"]
assert len(input_colors) == 12 and all(c in range(4) for c in input_colors)
assert all(input_colors[u] != input_colors[v] for u, v in edges)

# Every 2-coloring of T has the stated partition, and each forces the
# literal contradiction at vertices 6 and 10. Both vertices survive G-S.
assert {6, 10}.isdisjoint(S | T)
assert {0, 11}.issubset(G[6]) and {5, 9, 6}.issubset(G[10])
colorings_T = 0
for row in product(range(2), repeat=len(T)):
    c = dict(zip(sorted(T), row))
    if any(c[u] == c[v] for u in T for v in G[u] if v in T):
        continue
    colorings_T += 1
    assert c[0] == c[5] and c[4] == c[9] == c[11] and c[0] != c[11]
    allowed_6 = set(range(3)) - {c[0], c[11]}
    assert allowed_6 == {2}
    assert {c[5], c[9], 2} == set(range(3))
assert colorings_T == 2

# Exhaust the retained eleven-vertex Mycielski graph with color(0)=0.
# Permuting colors makes this restriction lose no proper coloring.
old_edges = [(u, v) for u, v in edges if u < 11 and v < 11]
assert len(old_edges) == 20
tested = 0
for tail in product(range(3), repeat=10):
    c = (0,) + tail
    tested += 1
    assert any(c[u] == c[v] for u, v in old_edges)
assert tested == 3 ** 10

z = 12
H = [row.copy() for row in G] + [S.copy()]
for s in S:
    H[s].add(z)
indices = sorted(set(range(12)) - S)
assert indices == data["clone_indices"]
families = [G[v] | ({z} if v in T else set()) for v in indices]
assert [sorted(I) for I in families] == data["clone_neighborhoods"]
for I in families:
    assert all(v not in H[u] for u, v in combinations(I, 2))
    clone = len(H)
    H.append(I.copy())
    for v in I:
        H[v].add(clone)
apex = len(H)
assert apex == 23
H.append(set(range(z + 1, apex)))
for clone in range(z + 1, apex):
    H[clone].add(apex)
assert len(H) == 24 and sum(map(len, H)) // 2 == 76
assert all(u not in row for u, row in enumerate(H))
assert all(u in H[v] for u, row in enumerate(H) for v in row)
assert not any(all(v in H[u] for u, v in combinations(triple, 2))
               for triple in combinations(range(len(H)), 3))
c = data["output_search"]["colors"]
assert len(c) == len(H) and set(c) == set(range(4))
assert all(c[u] != c[v] for u, row in enumerate(H) for v in row)
missing = []
for clone, I in zip(range(z + 1, apex), families):
    assert c[clone] != c[apex] and all(c[v] != c[clone] for v in I)
    missing.append(c[clone])
assert missing == [1, 2, 1, 2, 1, 2, 1, 2, 3, 1]

print(json.dumps({
    "status": "passed", "ordinary_finite_check": True,
    "input_vertices": 12, "input_edges": 22, "input_chromatic_number": 4,
    "S": sorted(S), "common_neighbors": sorted(common),
    "T_path": path, "proper_two_colorings_T": colorings_T,
    "nonextension_proof": "Both T colorings force vertex 6 to the third color, leaving no color at vertex 10.",
    "retained_Mycielski_three_colorings_exhausted": tested,
    "output_vertices": len(H), "output_edges": 76,
    "output_chromatic_number": 4, "triangles": 0,
    "all_clone_neighborhoods_independent": True,
    "missing_required_colors": missing,
    "scope": "Counterexample to the specified partial-clone rule even with nonvacuity and common neighbors; no existential graph-order bound or R2.H2 is disproved."
}, indent=2))
