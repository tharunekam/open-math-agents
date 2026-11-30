"""Independently check a bounded edge-deletion/identification exclusion.

Usage: python verify_bounded_identification_modifications.py PARENT REPORT OUT
The checker uses no coloring solver or discovery imports.  It reconstructs
every literal negative graph and its coloring, and separately enumerates
all minimal transversal cases forced by triangle-freeness.
"""
from pathlib import Path
from itertools import combinations
import hashlib, json, sys

parent_path, search_path, output_path = map(Path, sys.argv[1:])
raw = parent_path.read_bytes(); parent = json.loads(raw)
search = json.loads(search_path.read_text())
assert hashlib.sha256(raw).hexdigest() == search["parent_sha256"]
n = parent["extension_vertices"]; budget = search["maximum_deleted_edges"]
assert search["adjacent_pairs_included"] is True
E = {tuple(edge) for edge in parent["extension_edges"]}
assert len(E) == len(parent["extension_edges"])
G = [set() for _ in range(n)]
for u, v in E:
    assert 0 <= u < v < n
    G[u].add(v); G[v].add(u)
assert all(not G[u].intersection(G[v]) for u, v in E)
expected = set()
for u, v in combinations(range(n), 2):
    mandatory = frozenset({(u, v)}) if (u, v) in E else frozenset()
    paths = {frozenset({tuple(sorted((u, x))), tuple(sorted((x, y))), tuple(sorted((y, v)))})
             for x in G[u] - {v} for y in G[v] - {u} if (min(x, y), max(x, y)) in E}
    pending = [mandatory]; visited = set()
    while pending:
        deleted = pending.pop()
        if deleted in visited or len(deleted) > budget:
            continue
        visited.add(deleted)
        unhit = [path for path in paths if not path.intersection(deleted)]
        if not unhit:
            if all(any(not path.intersection(deleted - {edge}) for path in paths)
                   for edge in deleted - mandatory):
                expected.add((u, v, tuple(sorted(deleted))))
            continue
        if len(deleted) == budget:
            continue
        # Different traversal from the producer: lexicographically last
        # unhit path, and set states rather than integer support masks.
        path = max(unhit, key=lambda p: tuple(sorted(p)))
        pending.extend(deleted | {edge} for edge in path)

actual = set(); edge_checks = 0
for row in search["rows"]:
    u, v = row["pair"]
    deleted = frozenset(map(tuple, row["deleted_edges"]))
    assert len(deleted) == row["edge_loss"] <= budget and deleted <= E
    key = (u, v, tuple(sorted(deleted)))
    assert key not in actual
    actual.add(key)
    assert key in expected
    labels = [x for x in range(n) if x != v]
    position = {x: j for j, x in enumerate(labels)}
    mapping = [position[u if x == v else x] for x in range(n)]
    assert mapping == row["quotient_map"]
    final = set()
    for x, y in E - deleted:
        a, b = mapping[x], mapping[y]
        assert a != b
        final.add((min(a, b), max(a, b)))
    H = [set() for _ in range(n - 1)]
    for x, y in final:
        H[x].add(y); H[y].add(x)
    assert all(not H[x].intersection(H[y]) for x, y in final)
    literal_edges = [list(edge) for edge in sorted(final)]
    assert row["vertices"] == n - 1 and row["edge_count"] == len(final)
    assert hashlib.sha256(json.dumps(literal_edges, separators=(",", ":")).encode()).hexdigest() == row["edge_list_sha256"]
    oracle = row["five_coloring_oracle"]
    assert oracle["status"] == "colorable"
    colors = oracle["colors"]
    assert len(colors) == n - 1 and all(color in range(5) for color in colors)
    assert all(colors[x] != colors[y] for x, y in final)
    edge_checks += len(final)
assert actual == expected
assert len(actual) == search["candidate_count"] and search["complete_negative"]
report = {"status": "passed", "parent_certificate_sha256": hashlib.sha256(raw).hexdigest(),
          "search_certificate_sha256": hashlib.sha256(search_path.read_bytes()).hexdigest(),
          "parent_vertices": n, "parent_edges": len(E), "target_vertices": n - 1,
          "maximum_deleted_edges": budget, "adjacent_pairs_included": True,
          "all_minimal_transversals_recomputed": True,
          "candidate_graphs": len(actual), "explicit_five_colorings": len(actual),
          "surviving_edge_color_checks": edge_checks,
          "conclusion": "Every triangle-free graph obtained from this exact parent by deleting at most the stated number of edges and then identifying one pair that is nonadjacent after those deletions is five-colorable. If the pair was originally adjacent, deleting its joining edge counts toward the stated budget.",
          "scope": "A complete exclusion of this bounded modification family, not a global graph-order lower bound."}
output_path.write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps(report, indent=2), flush=True)
