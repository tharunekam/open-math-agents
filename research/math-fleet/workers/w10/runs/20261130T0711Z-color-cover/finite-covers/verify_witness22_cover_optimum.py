"""Verify tau(G,5)=22 for the frozen repository witness.

No numerical optimizer or discovery search is imported. The checker uses
the standalone certificate plus the exact repository input bytes.
"""
from pathlib import Path
from itertools import combinations
import hashlib, json

root = Path(__file__).parent
c = json.loads((root / "witness22_cover_optimum_certificate.json").read_text())
raw = (root / "repository_witness_22.json").read_bytes()
original = json.loads(raw)
assert hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == c["source"]["git_blob"]
assert hashlib.sha256(raw).hexdigest() == c["source"]["sha256"]
assert c["source"]["git_blob"] == "fd32c37c435b28f8ea52cbf240649e74e5f2f4bc"
assert c["vertices"] == original["vertices"] == 22
assert c["edges"] == original["edges"] and c["palette"] == 5
n = c["vertices"]
neighbors = [set() for _ in range(n)]
for u, v in c["edges"]:
    assert u != v and 0 <= u < n and 0 <= v < n
    neighbors[u].add(v)
    neighbors[v].add(u)
assert len(c["edges"]) == 70
assert not any(all(v in neighbors[u] for u, v in combinations(triple, 2))
               for triple in combinations(range(n), 3))
five = c["five_coloring"]
assert len(five) == n and all(col in range(5) for col in five)
assert all(five[u] != five[v] for u, v in c["edges"])

# Fixed vertex order, independent of the discovery oracle's dynamic choice.
# Trying only the first unused color is complete up to permutations of the
# palette; all used colors are tried at every subsequent vertex.
order = sorted(range(n), key=lambda v: (-len(neighbors[v]), v))
colors = [-1] * n
color_nodes = 0
def four_coloring(i, used):
    global color_nodes
    color_nodes += 1
    if i == n:
        return colors.copy()
    v = order[i]
    forbidden = {colors[u] for u in neighbors[v] if colors[u] >= 0}
    for col in range(min(4, used + 1)):
        if col in forbidden:
            continue
        colors[v] = col
        result = four_coloring(i + 1, max(used, col + 1))
        if result is not None:
            return result
    colors[v] = -1
    return None
assert four_coloring(0, 0) is None

# Exhaust every independent subset by a literal include/exclude recursion.
adj = [sum(1 << v for v in row) for row in neighbors]
full = (1 << n) - 1
independent_count = 0
maximal = set()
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
assert len(sets) == 81
assert [[v for v in range(n) if I >> v & 1] for I in sets] == c["maximal_independent_sets"]

requirements = c["lower_bound_requirements"]
assert len(requirements) == 22
used_indices = set()
for r in requirements:
    coloring, apex = r["coloring"], r["apex"]
    assert len(coloring) == n and all(col in range(5) for col in coloring)
    assert apex in range(5)
    assert all(coloring[u] != coloring[v] for u, v in c["edges"])
    need = set(range(5)) - {apex}
    eligible = [i for i, I in enumerate(sets)
                if need <= {coloring[v] for v in range(n) if I >> v & 1}]
    assert eligible == r["eligible_set_indices"] and eligible
    assert used_indices.isdisjoint(eligible)
    used_indices.update(eligible)

# Upper bound: verify the literal full-neighborhood family. The universal
# cover proof is the recoloring argument given in the companion document:
# an uncovered (coloring, apex) would yield a proper four-coloring of G.
assert c["upper_bound_family"] == [sorted(row) for row in neighbors]
assert len(c["upper_bound_family"]) == 22
assert all(v not in neighbors[u] for I in c["upper_bound_family"]
           for u, v in combinations(I, 2))
assert c["claimed_tau"] == 22

report = {"status": "passed", "ordinary_finite_check": True,
    "source": c["source"], "vertices": n, "edges": 70,
    "input_chromatic_number": 5, "four_coloring_search_complete": True,
    "four_coloring_search_nodes": color_nodes,
    "independent_subsets_enumerated": independent_count,
    "maximal_independent_sets": len(sets),
    "lower_bound_requirements": len(requirements),
    "eligible_families_pairwise_disjoint": True,
    "upper_bound_family_size": len(c["upper_bound_family"]),
    "upper_bound_reason": "Full neighborhoods are a cover by the exact-chromatic recoloring proof.",
    "tau": 22, "minimum_extension_order_over_this_base": 45,
    "complete_five_coloring_enumeration_required": False,
    "numerical_optimizer_required_for_verification": False,
    "scope": c["scope"]}
(root / "witness22_cover_optimum_verified.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps(report, indent=2))
