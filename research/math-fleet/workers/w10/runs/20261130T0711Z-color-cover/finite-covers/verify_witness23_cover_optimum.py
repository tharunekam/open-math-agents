"""Portable exact verification of tau(F23,5)=20, using only standard Python.

The lower proof checks 20 disjoint eligible supports. The upper proof
exhausts five-colorings of the literal extension graph, with no node or
time cutoff and no import of the discovery oracle or numerical optimizer.
"""
from pathlib import Path
from itertools import combinations
import hashlib, json

root = Path(__file__).parent
c = json.loads((root / "witness23_cover_optimum_certificate.json").read_text())
raw = (root / "repository_witness_22.json").read_bytes()
source = json.loads(raw)
assert hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == c["source"]["git_blob"]
assert hashlib.sha256(raw).hexdigest() == c["source"]["sha256"]
assert c["source"]["git_blob"] == "fd32c37c435b28f8ea52cbf240649e74e5f2f4bc"
assert c["added_vertex"] == 22 and c["added_neighbors"] == [16, 17]
assert c["base_vertices"] == 23 and c["palette"] == 5
assert sorted(c["base_edges"]) == sorted(source["edges"] + [[16,22], [17,22]])
G = [set() for _ in range(23)]
for u, v in c["base_edges"]:
    assert 0 <= u < v < 23
    G[u].add(v)
    G[v].add(u)
assert len(c["base_edges"]) == 72
assert not any(all(v in G[u] for u, v in combinations(triple, 2))
               for triple in combinations(range(23), 3))
five = c["base_five_coloring"]
assert len(five) == 23 and all(col in range(5) for col in five)
assert all(five[u] != five[v] for u, v in c["base_edges"])

# Recompute every independent subset and every maximal independent set.
adj = [sum(1 << v for v in row) for row in G]
full = (1 << 23) - 1
maximal = set()
independent_count = 0
def independent_subsets(chosen, available, dominated):
    global independent_count
    if not available:
        independent_count += 1
        if dominated == full:
            maximal.add(chosen)
        return
    bit = available & -available
    v = bit.bit_length() - 1
    rest = available ^ bit
    independent_subsets(chosen, rest, dominated)
    independent_subsets(chosen | bit, rest & ~adj[v], dominated | bit | adj[v])
independent_subsets(0, full, 0)
sets = sorted(maximal)
assert len(sets) == 87
assert [[v for v in range(23) if I >> v & 1] for I in sets] == c["maximal_independent_sets"]
assert len(c["lower_bound_requirements"]) == 20
used = set()
for r in c["lower_bound_requirements"]:
    colors, apex = r["coloring"], r["apex"]
    assert len(colors) == 23 and all(col in range(5) for col in colors)
    assert apex in range(5)
    assert all(colors[u] != colors[v] for u, v in c["base_edges"])
    need = set(range(5)) - {apex}
    eligible = [i for i, I in enumerate(sets)
                if need <= {colors[v] for v in range(23) if I >> v & 1}]
    assert eligible and eligible == r["eligible_set_indices"]
    assert used.isdisjoint(eligible)
    used.update(eligible)

# Rebuild the upper-bound extension from the actual independent family.
family = c["upper_bound_family"]
assert len(family) == 20
H = [row.copy() for row in G]
for I in family:
    assert len(I) == len(set(I)) and all(v in range(23) for v in I)
    assert all(v not in G[u] for u, v in combinations(I, 2))
    clone = len(H)
    H.append(set(I))
    for v in I:
        H[v].add(clone)
apex = len(H)
H.append(set(range(23, apex)))
for clone in range(23, apex):
    H[clone].add(apex)
edges = [[u,v] for u,row in enumerate(H) for v in sorted(row) if u<v]
assert len(H) == 44 and edges == c["extension_edges"]
assert c["extension_vertices"] == 44 and len(edges) == 232
six = five + [5] * 20 + [0]
assert all(six[u] != six[v] for u, v in edges)

# Independent dynamic search recomputes forbidden colors from scratch.
# Only unused colors are identified by symmetry, with apex color fixed 0.
colors = [-1] * len(H)
colors[apex] = 0
nodes = 0
def five_coloring():
    global nodes
    nodes += 1
    pending = [v for v, col in enumerate(colors) if col < 0]
    if not pending:
        return colors.copy()
    forbidden = {v: {colors[w] for w in H[v] if colors[w] >= 0} for v in pending}
    v = max(pending, key=lambda x: (len(forbidden[x]), len(H[x])))
    used_colors = {col for col in colors if col >= 0}
    tried_unused = False
    for col in range(5):
        if col in forbidden[v]:
            continue
        if col not in used_colors:
            if tried_unused:
                continue
            tried_unused = True
        colors[v] = col
        answer = five_coloring()
        if answer is not None:
            return answer
    colors[v] = -1
    return None
assert five_coloring() is None

# The finite rejection proves the family covers every proper five-coloring:
# a failed requirement assigns each clone a missing non-apex color, giving
# exactly a forbidden five-coloring of H. Conversely that assignment works.
assert c["claimed_tau"] == 20
report = {"status": "passed", "ordinary_finite_check": True,
    "source": c["source"], "added_vertex": 22, "added_neighbors": [16,17],
    "base_vertices": 23, "base_edges": 72,
    "independent_subsets_enumerated": independent_count,
    "maximal_independent_sets": len(sets),
    "lower_bound_requirements": 20, "eligible_families_pairwise_disjoint": True,
    "upper_bound_family_size": 20, "extension_vertices": 44,
    "extension_edges": 232, "extension_chromatic_number": 6,
    "five_coloring_search_complete": True, "five_coloring_search_nodes": nodes,
    "tau": 20, "scope": c["scope"]}
(root / "witness23_cover_optimum_verified.json").write_text(json.dumps(report, indent=2)+"\n")
print(json.dumps(report, indent=2))
