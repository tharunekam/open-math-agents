"""Independent bounded compression audit by incremental transversal antichains.

The producer/checker use recursive branching on an unhit path. This audit
instead processes all triangle clauses incrementally, retaining the minimal
deletion antichain after each clause. It imports no discovery or coloring
solver and checks every literal five-coloring against its reconstructed graph.
"""

from pathlib import Path
from itertools import combinations
from collections import Counter
import hashlib
import json

root = Path(__file__).parent


def identity(name):
    raw = (root / name).read_bytes()
    return {"filename": name, "bytes": len(raw),
            "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


names = ["witness25_cover_optimum_certificate.json", "WITNESS25_INDEPENDENT_REVIEW.json",
         "witness42_primary_mixed3_search.json", "verify_bounded_identification_modifications.py",
         "WITNESS42_THREE_EDGE_COMPRESSION_OBSTRUCTION.md",
         "verify_mixed_compression_independent_review.py"]
before = {name: identity(name) for name in names}
assert before[names[0]]["sha256"] == "3d4aa5360299e0570f76156ef2db076a42c426e22d1fb1fcc17bed0e51074497"
assert before[names[1]]["sha256"] == "dec985321432a3327428e64dbe696a50513dddf647641c5e4146eb60e8c8afc9"
assert before[names[2]]["sha256"] == "f35ad88c7655a9423463d5bc41dc1c68eefb33370992646f6a63638ab9557530"
assert before[names[3]]["sha256"] == "10086ec493a131cae203242d4216fbe73abb5190483b2856382f185bbf1729d6"
assert before[names[4]]["sha256"] == "68ac7ca3a113b68495231d9ae3a8120479e8d66a1dd875304dfa0e3615b3dec0"
parent = json.loads((root / names[0]).read_text())
prior = json.loads((root / names[1]).read_text())
data = json.loads((root / names[2]).read_text())
assert before[names[0]] in prior["files"]
assert prior["extension_exact_chromatic_number"] == 6
assert prior["extension_triangle_free"] is True
assert prior["extension_vertices"] == parent["extension_vertices"] == 42
assert prior["extension_edges"] == 225
assert prior["independent_coloring_searches"][-1]["colorable"] is False
assert prior["independent_coloring_searches"][-1]["complete"] is True
assert prior["independent_coloring_searches"][-1]["resource_cutoff"] is False
assert data["parent_sha256"] == before[names[0]]["sha256"]
assert Path(data["parent_certificate"]).name == names[0]
assert data["maximum_deleted_edges"] == 3
assert data["adjacent_pairs_included"] is True
assert data["complete_negative"] is True and data["positive_found"] is False
n, budget = 42, 3
edge_list = sorted(tuple(e) for e in parent["extension_edges"])
E = set(edge_list)
assert len(E) == len(edge_list) == 225
adj = [set() for _ in range(n)]
for u, v in edge_list:
    assert type(u) is int and type(v) is int and 0 <= u < v < n
    adj[u].add(v)
    adj[v].add(u)
assert all(adj[u].isdisjoint(adj[v]) for u, v in E)
edge_bits = {e: 1 << i for i, e in enumerate(edge_list)}


def bit(u, v):
    return edge_bits[(min(u, v), max(u, v))]


expected = set()
max_frontier = 0
clauses_processed = 0
pairs_checked = 0
pair_clause_counts = {}
for u, v in combinations(range(n), 2):
    pairs_checked += 1
    clauses = set()
    if (u, v) in E:
        clauses.add(bit(u, v))
    # Traverse middle edges, rather than enumerating pairs of endpoint
    # neighbors. Each surviving cross path gives one forbidden triangle.
    for a, b in edge_list:
        if len({u, v, a, b}) != 4:
            continue
        if a in adj[u] and b in adj[v]:
            clauses.add(bit(u, a) | bit(a, b) | bit(b, v))
        if b in adj[u] and a in adj[v]:
            clauses.add(bit(u, b) | bit(b, a) | bit(a, v))
    pair_clause_counts[(u, v)] = len(clauses)
    frontier = {0}
    for clause in sorted(clauses, key=lambda mask: (mask.bit_count(), mask)):
        clauses_processed += 1
        expanded = set()
        bits = [1 << i for i in range(len(edge_list)) if clause >> i & 1]
        for deleted in frontier:
            if deleted & clause:
                expanded.add(deleted)
            elif deleted.bit_count() < budget:
                expanded.update(deleted | one_edge for one_edge in bits)
        # For every true complete deletion set T of size<=budget, the
        # frontier contains some A subset T. Extending on this clause and
        # removing supersets preserves that invariant.
        minimal = []
        for candidate in sorted(expanded, key=lambda mask: (mask.bit_count(), mask)):
            if not any(previous & candidate == previous for previous in minimal):
                minimal.append(candidate)
        frontier = set(minimal)
        max_frontier = max(max_frontier, len(frontier))
        if not frontier:
            break
    for deleted in frontier:
        assert deleted.bit_count() <= budget
        assert all(deleted & clause for clause in clauses)
        for i in range(len(edge_list)):
            if deleted >> i & 1:
                smaller = deleted ^ (1 << i)
                assert any(not (smaller & clause) for clause in clauses)
        edges = tuple(edge_list[i] for i in range(len(edge_list)) if deleted >> i & 1)
        expected.add((u, v, edges))
assert pairs_checked == 861
assert len(expected) == 252
assert Counter(len(deleted) for _, _, deleted in expected) == {1: 6, 2: 55, 3: 191}
assert len({(u, v) for u, v, _ in expected}) == 74
assert not any((u, v) in E for u, v, _ in expected)

actual = set()
edge_checks = 0
for row in data["rows"]:
    u, v = row["pair"]
    assert type(u) is int and type(v) is int and 0 <= u < v < n
    deleted_rows = row["deleted_edges"]
    assert all(len(e) == 2 and all(type(x) is int for x in e) for e in deleted_rows)
    deleted = frozenset(tuple(e) for e in deleted_rows)
    assert len(deleted) == len(deleted_rows) == row["edge_loss"] <= budget
    assert deleted <= E
    assert (u, v) not in E - deleted
    key = (u, v, tuple(sorted(deleted)))
    assert key not in actual and key in expected
    actual.add(key)
    labels = [x for x in range(n) if x != v]
    positions = {x: j for j, x in enumerate(labels)}
    mapping = [positions[u if x == v else x] for x in range(n)]
    assert row["quotient_map"] == mapping
    final = set()
    for x, y in E - deleted:
        a, b = mapping[x], mapping[y]
        assert a != b
        final.add((min(a, b), max(a, b)))
    adjacency = [set() for _ in range(n - 1)]
    for a, b in final:
        adjacency[a].add(b)
        adjacency[b].add(a)
    assert all(adjacency[a].isdisjoint(adjacency[b]) for a, b in final)
    literal = [list(e) for e in sorted(final)]
    assert row["vertices"] == n - 1 and row["edge_count"] == len(final)
    assert hashlib.sha256(json.dumps(literal, separators=(",", ":")).encode()).hexdigest() == row["edge_list_sha256"]
    colors = row["five_coloring_oracle"]["colors"]
    assert row["five_coloring_oracle"]["status"] == "colorable"
    assert len(colors) == 41 and all(type(c) is int and 0 <= c < 5 for c in colors)
    assert all(colors[a] != colors[b] for a, b in final)
    edge_checks += len(final)
assert actual == expected
assert len(actual) == data["candidate_count"]
assert edge_checks == 54432
assert all(identity(name) == original for name, original in before.items())
report = {
    "status": "independently_verified_complete_three_edge_compression_exclusion",
    "files": list(before.values()), "files_unchanged_during_audit": True,
    "parent_vertices": 42, "parent_edges": 225, "parent_exact_chromatic_number": 6,
    "parent_exact_chromatic_reason": "Exact hash-bound prior independent full verification; no redundant non-five-colorability search rerun.",
    "all_unordered_pairs_checked": pairs_checked,
    "originally_adjacent_pairs_checked": len(E),
    "originally_nonadjacent_pairs_checked": pairs_checked - len(E),
    "maximum_original_edge_deletions": budget,
    "joining_edge_charged_if_originally_present": True,
    "independent_enumeration_method": "Incremental minimal-transversal antichains over all middle-edge path clauses and the mandatory joining-edge clause.",
    "incremental_clauses_processed": clauses_processed,
    "largest_intermediate_minimal_antichain": max_frontier,
    "complete_minimal_cases": len(expected),
    "case_counts_by_deleted_edges": dict(sorted(Counter(len(d) for _, _, d in expected).items())),
    "distinct_pairs_with_feasible_triangle_free_quotients": 74,
    "feasible_originally_adjacent_pairs": 0,
    "literal_five_colorings_checked": len(actual),
    "surviving_edge_color_inequalities_checked": edge_checks,
    "every_quotient_map_edge_list_hash_and_triangle_condition_checked": True,
    "completeness_argument": [
        "After the joining edge is removed if needed, every triangle created by identification corresponds exactly to a simple three-edge path between the two endpoints; every such path must lose an edge.",
        "Incremental antichain enumeration preserves, for each possible full transversal within budget, a retained partial transversal contained in it. At completion the antichain is exactly all inclusion-minimal feasible deletion sets within budget.",
        "Any larger or nonminimal deletion set within the budget contains one of those minimal transversals. Its quotient is a spanning subgraph of the checked five-colorable quotient and inherits that coloring."
    ],
    "conclusion": "For this exact42-vertex parent, deleting any at most3 original edges and identifying any pair that is nonadjacent afterward produces a five-colorable graph whenever the quotient is triangle-free.",
    "discovery_or_author_checker_imported": False,
    "coloring_solver_used": False, "search_timeout_or_resource_cutoff": False,
    "ordinary_finite_verification_only": True, "specific_instance_lean_verified": False,
    "four_or_more_deletions_excluded": False, "other_parents_or_multiple_identifications_excluded": False,
    "global_graph_order_minimum_claimed": False, "R2_H2_solved": False,
}
out = "WITNESS42_MIXED3_INDEPENDENT_REVIEW.json"
(root / out).write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps(identity(out)))
print(json.dumps({"pairs": pairs_checked, "cases": len(actual), "edge_checks": edge_checks,
                  "largest_antichain": max_frontier, "clauses_processed": clauses_processed}))
