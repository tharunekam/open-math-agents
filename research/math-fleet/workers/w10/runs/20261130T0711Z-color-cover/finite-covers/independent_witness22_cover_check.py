"""Independent finite proof check for tau(G22,5)=22."""
from pathlib import Path
from itertools import combinations
import hashlib
import json

root = Path(__file__).parent
data = json.loads((root / "repository_witness_22.json").read_bytes())
packing = json.loads((root / "witness22_cover_optimum_packing.json").read_bytes())
sets_data = json.loads((root / "pruned_cover_witness22_probe.json").read_bytes())
n = data["vertices"]
assert n == 22
edges = [tuple(e) for e in data["edges"]]
assert len(edges) == len(set(edges)) == 70
assert all(0 <= u < v < n for u, v in edges)
adj = [0] * n
for u, v in edges:
    adj[u] |= 1 << v
    adj[v] |= 1 << u
assert not any(all(adj[u] >> v & 1 for u, v in combinations(t, 2))
               for t in combinations(range(n), 3))
colors5 = data["five_coloring"]
assert len(colors5) == n and all(0 <= c < 5 for c in colors5)
assert all(colors5[u] != colors5[v] for u, v in edges)

# Exhaust all independent subsets by a disjoint include/exclude recurrence.
full = (1 << n) - 1
maximal = []
independent_count = 0
def enumerate_independent(available, chosen, dominated):
    global independent_count
    if not available:
        independent_count += 1
        if dominated == full:
            maximal.append(chosen)
        return
    bit = available & -available
    v = bit.bit_length() - 1
    rest = available ^ bit
    enumerate_independent(rest, chosen, dominated)
    enumerate_independent(rest & ~adj[v], chosen | bit,
                          dominated | bit | adj[v])
enumerate_independent(full, 0, 0)
claimed = [sum(1 << v for v in row)
           for row in sets_data["all_maximal_independent_sets"]]
assert len(maximal) == len(set(maximal)) == len(claimed) == 81
assert set(maximal) == set(claimed)
assert independent_count == 2995

# Every row is an actual proper coloring/apex requirement.
eligible = []
for row in packing["requirements"]:
    colors, apex = row["coloring"], row["apex"]
    assert len(colors) == n and all(0 <= c < 5 for c in colors)
    assert 0 <= apex < 5
    assert all(colors[u] != colors[v] for u, v in edges)
    mask = 0
    for j, independent in enumerate(claimed):
        seen = {colors[v] for v in range(n) if independent >> v & 1}
        if set(range(5)) - {apex} <= seen:
            mask |= 1 << j
    assert mask == row["eligible"] and mask != 0
    eligible.append(mask)
assert len(eligible) == packing["bound"] == 22
assert all(not (a & b)
           for i, a in enumerate(eligible) for b in eligible[i + 1:])

# Complete four-color search. Canonical color introduction loses only names
# of colors. There is no timeout, node limit, or heuristic rejection.
neighbors = [[v for v in range(n) if adj[u] >> v & 1] for u in range(n)]
assigned = [-1] * n
nodes = 0
def four_color_search(used):
    global nodes
    nodes += 1
    uncolored = [v for v in range(n) if assigned[v] < 0]
    if not uncolored:
        return tuple(assigned)
    def saturation(v):
        return len({assigned[w] for w in neighbors[v] if assigned[w] >= 0})
    v = max(uncolored, key=lambda x: (saturation(x), len(neighbors[x]), -x))
    forbidden = {assigned[w] for w in neighbors[v] if assigned[w] >= 0}
    for color in range(min(4, used + 1)):
        if color not in forbidden:
            assigned[v] = color
            answer = four_color_search(max(used, color + 1))
            if answer is not None:
                return answer
    assigned[v] = -1
    return None
assert four_color_search(0) is None

result = {
    "status": "independently_verified_exact_finite_cover_optimum",
    "graph_vertices": n,
    "graph_edges": len(edges),
    "triangle_free": True,
    "input_exact_chromatic_number": 5,
    "four_color_search_nodes": nodes,
    "four_color_search_complete": True,
    "input_sha256": hashlib.sha256((root / "repository_witness_22.json").read_bytes()).hexdigest(),
    "packing_sha256": hashlib.sha256((root / "witness22_cover_optimum_packing.json").read_bytes()).hexdigest(),
    "independent_sets_enumerated": independent_count,
    "maximal_independent_sets": len(maximal),
    "actual_proper_coloring_requirements": len(eligible),
    "eligible_families_pairwise_disjoint": True,
    "lower_bound": 22,
    "upper_bound": 22,
    "exact_tau_at_palette_5": 22,
    "upper_bound_reason": "All22 vertex neighborhoods form an independent cover by the verified full-neighborhood theorem for this finite triangle-free exact5-chromatic graph.",
    "lower_bound_reason": "Every independent set extends to a maximal independent set, and cannot satisfy two requirements whose eligible maximal-set families are disjoint. All22 actual requirements must be met.",
    "minimum_color_cover_extension_order": 45,
    "kernel_checked_for_this_specific_graph": False,
    "R2_H2_solved": False,
    "scope": "Exact optimum for this fixed repository graph. No claim about other22-vertex graphs, altered bases, or unrestricted6-chromatic minimum."
}
print(json.dumps(result, indent=2))
