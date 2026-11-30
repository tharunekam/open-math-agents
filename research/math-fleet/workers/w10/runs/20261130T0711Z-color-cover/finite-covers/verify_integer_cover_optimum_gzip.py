"""Check a compact integer branch proof and an actual cover extension.

Usage: python verify_integer_cover_optimum.py CERTIFICATE REPORT
Only the standard library is used.  This program imports no search producer,
optimizer, C++ program, or discovery requirement history.  The lower proof
is verified as a finite tree; the upper bound is checked by a separate,
complete coloring search with no time or node cutoff.
"""
from pathlib import Path
from itertools import combinations
from collections import Counter
import gzip, hashlib, json, sys

certificate_path = Path(sys.argv[1])
root = certificate_path.parent
c = json.loads(certificate_path.read_text())
raw = (root / "repository_witness_22.json").read_bytes()
source = json.loads(raw)
assert hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == c["source"]["git_blob"]
assert hashlib.sha256(raw).hexdigest() == c["source"]["sha256"]
assert c["source"]["git_blob"] == "fd32c37c435b28f8ea52cbf240649e74e5f2f4bc"
assert c["palette"] == 5
n = c["base_vertices"]
assert n == 22 + len(c["constructor"])
expected = list(map(tuple, source["edges"]))
for v, addition in enumerate(c["constructor"], start=22):
    neighbors = addition["neighbors"]
    assert addition["vertex"] == v and len(neighbors) == len(set(neighbors))
    assert all(isinstance(x, int) and 0 <= x < v for x in neighbors)
    expected.extend((x, v) for x in neighbors)
assert sorted(expected) == sorted(map(tuple, c["base_edges"]))
G = [set() for _ in range(n)]
for u, v in c["base_edges"]:
    assert 0 <= u < v < n
    G[u].add(v); G[v].add(u)
assert all(not G[u].intersection(G[v]) for u, v in c["base_edges"])
five = c["base_five_coloring"]
assert len(five) == n and all(color in range(5) for color in five)
assert all(five[u] != five[v] for u, v in c["base_edges"])

# Exhaustive include/exclude enumeration covers every independent subset.
adj = [sum(1 << v for v in row) for row in G]
whole = (1 << n) - 1
maximal = set(); independent_count = 0
def enumerate_independent(chosen, available, dominated):
    global independent_count
    if not available:
        independent_count += 1
        if dominated == whole:
            maximal.add(chosen)
        return
    bit = available & -available
    v = bit.bit_length() - 1
    rest = available ^ bit
    enumerate_independent(chosen, rest, dominated)
    enumerate_independent(chosen | bit, rest & ~adj[v], dominated | bit | adj[v])
enumerate_independent(0, whole, 0)
sets = sorted(maximal)
assert [[v for v in range(n) if mask >> v & 1] for mask in sets] == c["maximal_independent_sets"]
supports = []; weights = []
for row in c["lower_bound_requirements"]:
    colors, apex, weight = row["coloring"], row["apex"], row["weight"]
    assert len(colors) == n and all(color in range(5) for color in colors)
    assert apex in range(5) and isinstance(weight, int) and weight >= 0
    assert all(colors[u] != colors[v] for u, v in c["base_edges"])
    required = set(range(5)) - {apex}
    eligible = [j for j, mask in enumerate(sets)
                if required <= {colors[v] for v in range(n) if mask >> v & 1}]
    assert eligible and eligible == row["eligible_set_indices"]
    supports.append(sum(1 << j for j in eligible)); weights.append(weight)

proof_spec = c["branch_proof"]
assert Path(proof_spec["filename"]).name == proof_spec["filename"]
proof_bytes = (root / proof_spec["filename"]).read_bytes()
assert hashlib.sha256(proof_bytes).hexdigest() == proof_spec["sha256"]
if proof_spec.get("compression") == "gzip":
    proof_plain = gzip.decompress(proof_bytes)
    assert hashlib.sha256(proof_plain).hexdigest() == proof_spec["uncompressed_sha256"]
else:
    proof_plain = proof_bytes
proof = json.loads(proof_plain)
assert len(proof) == proof_spec["nodes"]
budget = proof_spec["root_budget"]
assert budget + 1 == c["claimed_tau"] and budget >= 0
positive = [(support, weight) for support, weight in zip(supports, weights) if weight]
seen = set(); kinds = Counter(); removals = 0
def reject(node_id, chosen, allowed, slots):
    """Every completion within slots contradicts the actual requirements."""
    global removals
    assert isinstance(node_id, int) and 0 <= node_id < len(proof)
    assert node_id not in seen
    seen.add(node_id)
    node = proof[node_id]; kind = node["kind"]; kinds[kind] += 1
    assert slots >= 0 and not chosen & allowed
    if kind == "budget":
        assert slots == 0
        assert not supports[node["row"]] & chosen
        return
    assert slots > 0
    charges = [0] * len(sets); total = 0
    for support, weight in positive:
        if support & chosen:
            continue
        total += weight
        active = support & allowed
        while active:
            bit = active & -active; active ^= bit
            charges[bit.bit_length() - 1] += weight
    capacity = max(charges, default=0)
    if kind == "weight":
        assert total > slots * capacity
        return
    assert total <= slots * capacity
    threshold = total - (slots - 1) * capacity
    if threshold > 0:
        for j, charge in enumerate(charges):
            if allowed >> j & 1 and charge < threshold:
                allowed &= ~(1 << j); removals += 1
    if kind == "empty":
        support = supports[node["row"]]
        assert not support & chosen and not support & allowed
        return
    if kind == "packing":
        assert len(node["rows"]) > slots
        used = 0
        for index in node["rows"]:
            support = supports[index]
            assert not support & chosen
            active = support & allowed
            assert active and not active & used
            used |= active
        return
    assert kind == "branch"
    support = supports[node["row"]]
    assert not support & chosen
    items, children = node["items"], node["children"]
    assert items and len(items) == len(children) == len(set(items))
    assert all(isinstance(j, int) and 0 <= j < len(sets) for j in items)
    assert sum(1 << j for j in items) == support & allowed
    for item, child in zip(items, children):
        assert child > node_id
        allowed &= ~(1 << item)
        reject(child, chosen | (1 << item), allowed, slots - 1)
reject(0, 0, (1 << len(sets)) - 1, budget)
assert len(seen) == len(proof)
print(json.dumps({"lower_branch_proof": "passed", "requirements": len(supports),
                  "nodes": len(seen), "integer_lower_bound": budget + 1}), flush=True)

# Actual upper construction and explicit six-coloring.
family = c["upper_bound_family"]
assert len(family) == c["claimed_tau"]
H = [row.copy() for row in G]
for independent in family:
    assert len(independent) == len(set(independent))
    assert all(isinstance(v, int) and 0 <= v < n for v in independent)
    assert all(v not in G[u] for u, v in combinations(independent, 2))
    clone = len(H); H.append(set(independent))
    for v in independent:
        H[v].add(clone)
apex = len(H); H.append(set(range(n, apex)))
for clone in range(n, apex):
    H[clone].add(apex)
edges = [[u, v] for u, row in enumerate(H) for v in sorted(row) if u < v]
assert len(H) == c["extension_vertices"] == n + len(family) + 1
assert edges == c["extension_edges"]
assert all(not H[u].intersection(H[v]) for u, v in edges)
six = five + [5] * len(family) + [0]
assert all(six[u] != six[v] for u, v in edges)

def find_coloring(graph, palette, fixed=None):
    colors = [-1] * len(graph); nodes = 0
    if fixed is not None:
        colors[fixed[0]] = fixed[1]
    def visit():
        nonlocal nodes
        nodes += 1
        pending = [v for v, color in enumerate(colors) if color < 0]
        if not pending:
            return colors.copy()
        forbidden = {v: {colors[w] for w in graph[v] if colors[w] >= 0} for v in pending}
        v = max(pending, key=lambda x: (len(forbidden[x]), len(graph[x])))
        used = {color for color in colors if color >= 0}; unused_tried = False
        for color in range(palette):
            if color in forbidden[v]:
                continue
            if color not in used:
                if unused_tried:
                    continue
                unused_tried = True
            colors[v] = color
            answer = visit()
            if answer is not None:
                return answer
        colors[v] = -1
        return None
    return visit(), nodes
source_graph = [set() for _ in range(22)]
for u, v in source["edges"]:
    source_graph[u].add(v); source_graph[v].add(u)
four_answer, four_nodes = find_coloring(source_graph, 4)
assert four_answer is None
five_answer, five_nodes = find_coloring(H, 5, (apex, 0))
assert five_answer is None
report = {"status": "passed", "ordinary_finite_certificate": True,
    "certificate_sha256": hashlib.sha256(certificate_path.read_bytes()).hexdigest(),
    "branch_proof_sha256": proof_spec["sha256"], "source": c["source"],
    "constructor": c["constructor"], "base_vertices": n,
    "base_edges": len(c["base_edges"]), "base_chromatic_number": 5,
    "independent_subsets_enumerated": independent_count,
    "maximal_independent_sets": len(sets), "actual_requirements": len(supports),
    "positive_weight_requirements": len(positive), "branch_nodes_checked": len(seen),
    "branch_node_kinds": dict(kinds), "weighted_item_exclusions": removals,
    "integer_lower_bound": budget + 1, "upper_bound_family_size": len(family),
    "tau": c["claimed_tau"], "source_four_coloring_search_complete": True,
    "source_four_coloring_search_nodes": four_nodes,
    "extension_vertices": len(H), "extension_edges": len(edges),
    "extension_chromatic_number": 6, "five_coloring_search_complete": True,
    "five_coloring_search_nodes": five_nodes, "scope": c["scope"]}
Path(sys.argv[2]).write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps(report, indent=2), flush=True)
