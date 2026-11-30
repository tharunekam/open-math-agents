"""Verify a weighted exact cover minimum for an augmentation of the frozen G22.

Usage: python verify_weighted_cover_optimum.py CERTIFICATE.json REPORT.json
This verifier uses only the Python standard library and exact finite search.
It imports no numerical optimizer or discovery coloring implementation.
"""
from pathlib import Path
from itertools import combinations
import hashlib, json, sys

root = Path(__file__).parent
c = json.loads(Path(sys.argv[1]).read_text())
raw = (root / "repository_witness_22.json").read_bytes()
source = json.loads(raw)
assert hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == c["source"]["git_blob"]
assert hashlib.sha256(raw).hexdigest() == c["source"]["sha256"]
assert c["source"]["git_blob"] == "fd32c37c435b28f8ea52cbf240649e74e5f2f4bc"
assert c["palette"] == 5
n = c["base_vertices"]
assert n == 22 + len(c["constructor"])
expected_edges = [tuple(e) for e in source["edges"]]
for offset, addition in enumerate(c["constructor"], start=22):
    assert addition["vertex"] == offset
    assert len(addition["neighbors"]) == len(set(addition["neighbors"]))
    assert all(0 <= v < offset for v in addition["neighbors"])
    expected_edges += [(v, offset) for v in addition["neighbors"]]
assert sorted(map(tuple, c["base_edges"])) == sorted(expected_edges)
G = [set() for _ in range(n)]
for u, v in c["base_edges"]:
    assert 0 <= u < v < n
    G[u].add(v)
    G[v].add(u)
assert not any(all(v in G[u] for u, v in combinations(triple, 2))
               for triple in combinations(range(n), 3))
five = c["base_five_coloring"]
assert len(five) == n and all(col in range(5) for col in five)
assert all(five[u] != five[v] for u, v in c["base_edges"])

# All independent subsets, by binary include/exclude choices.
adj = [sum(1 << v for v in row) for row in G]
full = (1 << n) - 1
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
assert [[v for v in range(n) if I >> v & 1] for I in sets] == c["maximal_independent_sets"]
tau = c["claimed_tau"]
capacity = c["lower_weight_capacity"]
assert isinstance(capacity, int) and capacity > 0
charges = [0] * len(sets)
total_weight = 0
for r in c["lower_bound_requirements"]:
    colors, apex, weight = r["coloring"], r["apex"], r["weight"]
    assert isinstance(weight, int) and weight > 0
    assert len(colors) == n and all(col in range(5) for col in colors)
    assert apex in range(5)
    assert all(colors[u] != colors[v] for u, v in c["base_edges"])
    need = set(range(5)) - {apex}
    eligible = [i for i, I in enumerate(sets)
                if need <= {colors[v] for v in range(n) if I >> v & 1}]
    assert eligible and eligible == r["eligible_set_indices"]
    for i in eligible:
        charges[i] += weight
    total_weight += weight
assert max(charges) <= capacity
assert total_weight == c["lower_total_weight"]
assert capacity * (tau - 1) < total_weight <= capacity * tau

# Build the entire actual extension from the independent family.
family = c["upper_bound_family"]
assert len(family) == tau
H = [row.copy() for row in G]
for I in family:
    assert len(I) == len(set(I)) and all(v in range(n) for v in I)
    assert all(v not in G[u] for u, v in combinations(I, 2))
    clone = len(H)
    H.append(set(I))
    for v in I:
        H[v].add(clone)
apex = len(H)
H.append(set(range(n, apex)))
for clone in range(n, apex):
    H[clone].add(apex)
edges = [[u,v] for u,row in enumerate(H) for v in sorted(row) if u<v]
assert len(H) == c["extension_vertices"] == n + tau + 1
assert edges == c["extension_edges"]
six = five + [5] * tau + [0]
assert all(six[u] != six[v] for u, v in edges)

# A separate complete dynamic search recomputes saturation from graph data.
# With apex color fixed 0, unused colors are interchangeable. All available
# used colors and exactly one unused representative are tried at each node.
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

# An uncovered requirement would color every clone by a missing non-apex
# color, contradicting this complete rejection. This proves the upper bound.
report = {"status": "passed", "ordinary_finite_check": True,
    "source": c["source"], "constructor": c["constructor"],
    "base_vertices": n, "base_edges": len(c["base_edges"]),
    "independent_subsets_enumerated": independent_count,
    "maximal_independent_sets": len(sets),
    "lower_bound_requirements": len(c["lower_bound_requirements"]),
    "weight_capacity_per_independent_set": capacity,
    "total_requirement_weight": total_weight,
    "maximum_maximal_set_charge": max(charges),
    "weighted_integer_lower_bound": tau,
    "upper_bound_family_size": tau, "extension_vertices": len(H),
    "extension_edges": len(edges), "extension_chromatic_number": 6,
    "five_coloring_search_complete": True, "five_coloring_search_nodes": nodes,
    "tau": tau, "scope": c["scope"]}
Path(sys.argv[2]).write_text(json.dumps(report, indent=2)+"\n")
print(json.dumps(report, indent=2))
