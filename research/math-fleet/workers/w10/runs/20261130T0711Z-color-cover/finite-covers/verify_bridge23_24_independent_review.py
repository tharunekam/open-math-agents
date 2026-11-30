"""Independent replay of the compact F26 bridge optimum certificate.

This implementation uses a stack of set-valued proof states, recomputes
item charges from item-to-row incidence, and checks all branches and leaves.
It imports neither the producer, the author's checker, an optimizer, nor
the large requirement-discovery history. The new upper graph is checked
with the previously reviewed separate named-color C++ solver.
"""

from pathlib import Path
from collections import Counter
from itertools import combinations
import hashlib
import gzip
import json
import subprocess
import time

root = Path(__file__).parent


def identity(name):
    raw = (root / name).read_bytes()
    return {"filename": name, "bytes": len(raw),
            "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def make_graph(n, edges):
    adj = [0] * n
    assert len(edges) == len({tuple(e) for e in edges})
    for u, v in edges:
        assert type(u) is int and type(v) is int and 0 <= u < v < n
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    assert all(not (adj[u] & adj[v]) for u, v in edges)
    return adj


def proper_coloring(n, edges, colors, palette):
    assert len(colors) == n
    assert all(type(c) is int and 0 <= c < palette for c in colors)
    assert all(colors[u] != colors[v] for u, v in edges)


certificate_name = "witness26_23_24_optimum_certificate.json"
tree_name = "witness26_23_24_branch_proof.json.gz"
source_name = "repository_witness_22.json"
prior_name = "WITNESS23_INDEPENDENT_REVIEW.json"
bound_names = [certificate_name, tree_name, source_name, prior_name,
               "verify_integer_cover_optimum_gzip.py", "verify_bridge23_24_independent_review.py",
               "witness23_independent_coloring.cpp"]
before = {name: identity(name) for name in bound_names}
assert before[certificate_name]["sha256"] == "7d97e2bc0c0a6302a46c5aed2bc8a940a664d3f38ba64d3cad7b7511fbb463d5"
assert before[tree_name]["sha256"] == "79d7b053edcf31d8f432d2988ea76246887b0e9b37457f838f3a93e1f839889c"
assert before[source_name]["sha256"] == "2847e56986c36f86cd714001d418fd760db60e472c6e9f04b678bddee306d22b"
assert before[source_name]["git_blob"] == "fd32c37c435b28f8ea52cbf240649e74e5f2f4bc"
assert before[prior_name]["sha256"] == "510bc8e0585e53e36e2b872c2d4e549814c3031a1ba617e8493b60454d278efa"
certificate = json.loads((root / certificate_name).read_text())
tree_plain = gzip.decompress((root / tree_name).read_bytes())
assert len(tree_plain) == 4973319
assert hashlib.sha256(tree_plain).hexdigest() == "4691cc0e0028ac27a625fae5db8c4c6c63523b480ab5e8542144af34cf7fe262"
tree = json.loads(tree_plain)
source = json.loads((root / source_name).read_text())
prior = json.loads((root / prior_name).read_text())
assert before[source_name] in prior["files"]
assert prior["baseline_exact_chromatic_number"] == 5
old_search = prior["independent_searches"][0]
assert old_search["vertices"] == 22 and old_search["palette"] == 4
assert old_search["colorable"] is False and old_search["complete"] is True
assert old_search["resource_cutoff"] is False
assert certificate["source"]["repository"] == "tharunekam/open-math-agents"
assert certificate["source"]["commit"] == "d8effeb0081765561a56872267dbde2c8e870aee"
assert certificate["source"]["git_blob"] == before[source_name]["git_blob"]
assert certificate["source"]["sha256"] == before[source_name]["sha256"]
assert certificate["palette"] == 5
assert certificate["base_vertices"] == 26
assert certificate["constructor"] == [
    {"vertex": 22, "neighbors": [16, 17]},
    {"vertex": 23, "neighbors": [10, 11]},
    {"vertex": 24, "neighbors": [6, 8]},
    {"vertex": 25, "neighbors": [23, 24]},
]
expected_edges = source["edges"].copy()
for addition in certificate["constructor"]:
    expected_edges.extend([v, addition["vertex"]] for v in addition["neighbors"])
assert sorted(certificate["base_edges"]) == sorted(expected_edges)
edges = certificate["base_edges"]
assert len(edges) == 78
adj = make_graph(26, edges)
proper_coloring(26, edges, certificate["base_five_coloring"], 5)

# Iterative generation gives each independent subset exactly once, by its
# membership choice at each new vertex. No maximality search is trusted.
independent = [0]
for v, neighbors in enumerate(adj):
    independent += [I | (1 << v) for I in independent if not (I & neighbors)]
assert len(independent) == len(set(independent))
maximal = sorted(I for I in independent
                 if all((I >> v & 1) or (I & adj[v]) for v in range(26)))
assert len(maximal) == 186
assert [[v for v in range(26) if I >> v & 1] for I in maximal] == \
    certificate["maximal_independent_sets"]

support_sets = []
weights = []
for row in certificate["lower_bound_requirements"]:
    colors, apex, weight = row["coloring"], row["apex"], row["weight"]
    proper_coloring(26, edges, colors, 5)
    assert type(apex) is int and 0 <= apex < 5
    assert type(weight) is int and weight >= 0
    classes = [sum(1 << v for v in range(26) if colors[v] == color)
               for color in range(5) if color != apex]
    support = [i for i, I in enumerate(maximal) if all(I & C for C in classes)]
    assert support and support == row["eligible_set_indices"]
    support_sets.append(frozenset(support))
    weights.append(weight)
assert len(support_sets) == 1275
positive = frozenset(r for r, w in enumerate(weights) if w > 0)
assert len(positive) == 93
item_weight_rows = [positive.intersection(r for r, support in enumerate(support_sets) if i in support)
                    for i in range(len(maximal))]

proof_spec = certificate["branch_proof"]
assert proof_spec["filename"] == tree_name
assert proof_spec["sha256"] == before[tree_name]["sha256"]
assert proof_spec["compression"] == "gzip"
assert proof_spec["uncompressed_sha256"] == hashlib.sha256(tree_plain).hexdigest()
assert proof_spec["nodes"] == len(tree) == 103431
assert proof_spec["root_budget"] == 15
assert certificate["claimed_tau"] == 16
budget = 15
stack = [(0, frozenset(), frozenset(range(186)), budget)]
seen = set()
kinds = Counter()
weighted_exclusions = 0
largest_total = largest_capacity = largest_product = 0
max_depth = 0


def valid_row(index):
    assert type(index) is int and 0 <= index < len(support_sets)
    return support_sets[index]


while stack:
    node_id, chosen, allowed, slots = stack.pop()
    assert type(node_id) is int and 0 <= node_id < len(tree)
    assert node_id not in seen
    seen.add(node_id)
    assert chosen.isdisjoint(allowed)
    assert slots == budget - len(chosen) and slots >= 0
    max_depth = max(max_depth, len(chosen))
    node = tree[node_id]
    kind = node["kind"]
    kinds[kind] += 1
    if kind == "budget":
        assert slots == 0
        assert valid_row(node["row"]).isdisjoint(chosen)
        continue
    assert slots > 0
    unmet = frozenset(r for r in positive if support_sets[r].isdisjoint(chosen))
    total = sum(weights[r] for r in unmet)
    charges = {i: sum(weights[r] for r in item_weight_rows[i].intersection(unmet))
               for i in allowed}
    capacity = max(charges.values(), default=0)
    largest_total = max(largest_total, total)
    largest_capacity = max(largest_capacity, capacity)
    largest_product = max(largest_product, slots * capacity)
    if kind == "weight":
        assert total > slots * capacity
        continue
    assert total <= slots * capacity
    # Any completion containing i can meet at most charge(i) plus
    # (slots-1)*capacity weight. Exclude precisely the items failing this
    # necessary inequality, using arbitrary-precision integer arithmetic.
    kept = frozenset(i for i in allowed if charges[i] + (slots - 1) * capacity >= total)
    weighted_exclusions += len(allowed) - len(kept)
    if kind == "empty":
        support = valid_row(node["row"])
        assert support.isdisjoint(chosen) and support.isdisjoint(kept)
        continue
    if kind == "packing":
        row_ids = node["rows"]
        assert len(row_ids) > slots and len(row_ids) == len(set(row_ids))
        used = set()
        for row_id in row_ids:
            support = valid_row(row_id)
            assert support.isdisjoint(chosen)
            surviving = support.intersection(kept)
            assert surviving and used.isdisjoint(surviving)
            used.update(surviving)
        continue
    assert kind == "branch"
    support = valid_row(node["row"])
    assert support.isdisjoint(chosen)
    items, children = node["items"], node["children"]
    assert len(items) == len(children) > 0
    assert len(items) == len(set(items))
    assert all(type(i) is int and 0 <= i < 186 for i in items)
    assert set(items) == support.intersection(kept)
    earlier = set()
    for item, child in zip(items, children):
        assert type(child) is int and node_id < child < len(tree)
        earlier.add(item)
        child_allowed = kept.difference(earlier)
        stack.append((child, chosen.union([item]), child_allowed, slots - 1))
assert seen == set(range(len(tree)))
print(json.dumps({"independent_lower_tree": "passed", "nodes": len(seen),
                  "kinds": dict(kinds), "weighted_exclusions": weighted_exclusions,
                  "independent_subsets": len(independent), "containers": len(maximal)}), flush=True)

# Reconstruct the arbitrary actual upper family, without assuming any
# retained-old-vertex indexing or discovery seed construction.
family = certificate["upper_bound_family"]
assert len(family) == 16
upper_edges = {tuple(e) for e in edges}
for clone, members in enumerate(family, 26):
    assert len(members) == len(set(members))
    assert all(type(v) is int and 0 <= v < 26 for v in members)
    mask = sum(1 << v for v in members)
    assert all(not (mask & adj[v]) for v in members)
    upper_edges.update((v, clone) for v in members)
apex = 42
upper_edges.update((clone, apex) for clone in range(26, apex))
upper_edges = [list(e) for e in sorted(upper_edges)]
assert certificate["extension_vertices"] == 43
assert upper_edges == certificate["extension_edges"] and len(upper_edges) == 227
make_graph(43, upper_edges)
proper_coloring(43, upper_edges, certificate["base_five_coloring"] + [5] * 16 + [0], 6)
data_dir = root / "review-data"
data_dir.mkdir(exist_ok=True)
graph_path = data_dir / "witness26_bridge23_24_extension.graph"
graph_path.write_text("43 227 5 42\n" + "\n".join(f"{u} {v}" for u, v in upper_edges) + "\n")
binary = root / "bridge23_24_independent_coloring"
subprocess.run(["g++", "-O3", "-std=c++17", str(root / "witness23_independent_coloring.cpp"),
                "-o", str(binary)], check=True)
start = time.monotonic()
completed = subprocess.run([str(binary), str(graph_path)], check=True, capture_output=True, text=True)
search = json.loads(completed.stdout)
search["elapsed_seconds"] = time.monotonic() - start
assert search["vertices"] == 43 and search["edges"] == 227
assert search["palette"] == 5 and search["fixed_vertex"] == 42
assert search["colorable"] is False and search["complete"] is True
assert search["resource_cutoff"] is False and search["unused_color_symmetry_pruning"] is False
print(json.dumps(search), flush=True)
assert all(identity(name) == original for name, original in before.items())
report = {
    "status": "independently_verified_exact_bridge_cover_minimum",
    "files": list(before.values()), "files_unchanged_during_audit": True,
    "constructor": certificate["constructor"], "base_vertices": 26, "base_edges": 78,
    "base_exact_chromatic_number": 5,
    "base_reason": "Contains the exact hash-bound G22 whose four-color rejection was independently completed earlier, and has a checked proper five-coloring.",
    "complete_independent_subsets_enumerated": len(independent),
    "complete_maximal_independent_containers": len(maximal),
    "actual_proper_requirements_checked": len(support_sets),
    "positive_literal_integer_weights": len(positive),
    "total_literal_weight": sum(weights),
    "every_eligible_support_recomputed": True,
    "compact_tree_nodes_checked": len(seen), "node_kinds": dict(kinds),
    "compressed_tree_bytes": before[tree_name]["bytes"],
    "uncompressed_tree_bytes": len(tree_plain),
    "uncompressed_tree_sha256": hashlib.sha256(tree_plain).hexdigest(),
    "largest_selected_depth": max_depth,
    "weighted_item_exclusions_verified": weighted_exclusions,
    "largest_unmet_weight": largest_total,
    "largest_item_capacity": largest_capacity,
    "largest_slots_times_capacity": largest_product,
    "arithmetic": "Python arbitrary-precision integers only",
    "root_cover_budget_rejected": budget,
    "lower_bound_proof": [
        "Every independent set extends to one of the completely enumerated maximal independent sets. Extension preserves every met requirement.",
        "Therefore an actual cover of size at most15 would give a set of at most15 container indices hitting all1275 checked actual requirements.",
        "At each proof node, nonnegative literal weights bound the total unmet weight any remaining slots can hit; the exact item exclusion inequality is checked separately for every removed candidate.",
        "Every branch chooses an actual unmet requirement and includes exactly all its surviving eligible items. Ordered exclusion of earlier candidates partitions all possible completions by their first chosen candidate.",
        "Every leaf has a checked empty support, zero remaining budget with an unmet requirement, too many pairwise-disjoint supports, or an exact weighted-capacity contradiction. Every node is reached exactly once."
    ],
    "candidate_domination_used": False, "root_subsumption_trusted": False,
    "large_discovery_history_trusted": False, "floating_point_values_used": False,
    "author_search_or_checker_imported": False,
    "upper_family_size": 16, "upper_family_arbitrary_independent_sets": True,
    "independent_complete_upper_search": search,
    "exact_tau_at_palette5": 16,
    "extension_vertices": 43, "extension_edges": 227,
    "extension_triangle_free": True, "extension_exact_chromatic_number": 6,
    "minimum_extension_order_for_this_base": 43,
    "original_F25_minimum_extension_order": 42,
    "bridge_improves_original_F25_cost": False,
    "ordinary_finite_verification_only": True, "specific_instance_lean_verified": False,
    "other_bridge_neighborhoods_excluded": False, "global_graph_order_minimum_claimed": False,
    "novelty_claimed": False, "R2_H2_solved": False,
}
name = "WITNESS26_23_24_INDEPENDENT_REVIEW.json"
(root / name).write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps(identity(name)), flush=True)
