#!/usr/bin/env python3
"""Independent finite replay of the conditional wheel/closed-component proof.

Uses disjoint-set incidence components and explicitly splits closed links.
Imports no author code. Default mode is read-only; --emit writes this receipt.
"""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import argparse
import json

HERE = Path(__file__).resolve().parent
AUTHOR = {
    "CLOSED_COMPONENT_DICHOTOMY.md": "644c253afa0ad348fc1992a99f49db9fc6e26f8e99fdccdd475d2fde59966ad3",
    "verify_closed_components.py": "68da04d58491a0a1fa821cbcfbdd54be0cec83eea2dbc5294fec307debb2b566",
    "CLOSED_COMPONENT_CERTIFICATE.json": "ead2fe6008d5a77c28c4eab6fa216d8b302db23fae2150c90ad915c8ed10df1f",
    "AUTHOR_MANIFEST.json": "9911c532051ff5f201c408981a22c1e723a5abb45214925c5d6c5abd487490cd",
}
DEPENDENCIES = {
    "wheel-code/WHEEL_CODE_SELF_ORTHOGONALITY.md": "8f56d01ac80c4ad29e467da7481c7e8bcea4460c2b0a08c545cf4aa0a22a0194",
    "wheel-code/INDEPENDENT_WHEEL_CODE_REVIEW.json": "1f94bd0e1a05d59ab07cb9ee5078d2bfa9811ea9af6a492960c405dfc49feb03",
    "binary-labels/BINARY_LABEL_ASSESSMENT.md": "ef09913a6796d741d9402b904268c2937c388d0f7e16157789c00cec0a724485",
    "binary-labels/INDEPENDENT_BINARY_LABEL_REVIEW.json": "ab671fc2daa2ab26824c44e76e0a3572babbdc9eb546bcc6f5b48634f6aa60a2",
}


class DSU:
    def __init__(self, size):
        self.parent = list(range(size))

    def find(self, x):
        while self.parent[x] != x:
            self.parent[x] = self.parent[self.parent[x]]
            x = self.parent[x]
        return x

    def join(self, x, y):
        self.parent[self.find(x)] = self.find(y)

    def groups(self, active):
        groups = defaultdict(list)
        for x in active:
            groups[self.find(x)].append(x)
        return sorted((sorted(v) for v in groups.values()), key=lambda v: v[0])


def link_inventory(n, faces):
    result = []
    for apex in range(n):
        ds = DSU(n)
        degree = [0] * n
        for face in faces:
            if apex in face:
                u, v = [x for x in face if x != apex]
                degree[u] += 1
                degree[v] += 1
                ds.join(u, v)
        parts = []
        for vertices in ds.groups(v for v in range(n) if degree[v]):
            counts = sorted(degree[v] for v in vertices)
            if len(vertices) >= 3 and all(x == 2 for x in counts):
                kind = "cycle"
            elif len(vertices) == 3 and counts == [1, 1, 2]:
                kind = "path2"
            else:
                return None
            parts.append((kind, vertices))
        result.append(parts)
    return result


def closed_normalization(n, faces):
    """Actually replace a vertex by one copy for each incident link cycle."""
    inventory = link_inventory(n, faces)
    assert inventory is not None
    copies = {}
    degrees = []
    for apex, parts in enumerate(inventory):
        for j, (kind, vertices) in enumerate(parts):
            assert kind == "cycle"
            degrees.append(len(vertices))
            for neighbor in vertices:
                copies[apex, neighbor] = (apex, j)
    labels = sorted(set(copies.values()))
    index = {label: j for j, label in enumerate(labels)}
    normalized = []
    for face in faces:
        transformed = []
        for apex in face:
            other = [v for v in face if v != apex]
            assert copies[apex, other[0]] == copies[apex, other[1]]
            transformed.append(index[copies[apex, other[0]]])
        normalized.append(tuple(sorted(transformed)))
    assert len(set(normalized)) == len(faces)
    edge_degrees = Counter(edge for face in normalized for edge in combinations(face, 2))
    assert set(edge_degrees.values()) == {2}
    new_links = link_inventory(len(labels), normalized)
    assert new_links is not None
    assert all(len(parts) == 1 and parts[0][0] == "cycle" for parts in new_links)
    original_edges = {edge for face in faces for edge in combinations(face, 2)}
    V, E, F = len(labels), len(edge_degrees), len(normalized)
    assert E == len(original_edges) and sum(degrees) == 2 * E and 3 * F == 2 * E
    chi = V - E + F
    if min(degrees) >= 6:
        assert E >= 3 * V and chi <= 0
    return {"kind": "closed", "normalized_vertices": V, "edges": E, "faces": F,
            "minimum_link_length": min(degrees), "Euler_characteristic": chi}


def classify(n, faces):
    faces = sorted(set(tuple(sorted(face)) for face in faces))
    assert all(len(face) == 3 and len(set(face)) == 3 for face in faces)
    if link_inventory(n, faces) is None:
        return None
    incidence = defaultdict(list)
    for i, face in enumerate(faces):
        for edge in combinations(face, 2):
            incidence[edge].append(i)
    assert all(len(fids) in (1, 2) for fids in incidence.values())
    ds = DSU(len(faces))
    for fids in incidence.values():
        for i in fids[1:]:
            ds.join(fids[0], i)
    result = []
    for group in ds.groups(range(len(faces))):
        chosen = [faces[i] for i in group]
        boundary = {edge for face in chosen for edge in combinations(face, 2)
                    if len(incidence[edge]) == 1}
        if not boundary:
            result.append(closed_normalization(n, chosen))
            continue
        common = set(chosen[0])
        for face in chosen[1:]:
            common.intersection_update(face)
        assert len(common) == 1
        center = common.pop()
        rim = {tuple(x for x in face if x != center) for face in chosen}
        assert rim == boundary and len(rim) == len(chosen)
        rim_degree = Counter(x for edge in rim for x in edge)
        assert set(rim_degree.values()) == {2}
        rds = DSU(n)
        for u, v in rim:
            rds.join(u, v)
        assert len(rds.groups(sorted(rim_degree))) == 1
        assert all(len(incidence[tuple(sorted((center, v)))]) == 2 for v in rim_degree)
        result.append({"kind": "wheel", "rim_length": len(rim)})
    return result


def make_wheel(center, rim):
    return {tuple(sorted((center, rim[i-1], rim[i]))) for i in range(len(rim))}


def finite_replay(certificate):
    triples = list(combinations(range(5), 3))
    admitted, kinds = 0, Counter()
    for mask in range(1 << len(triples)):
        faces = [triple for i, triple in enumerate(triples) if mask & (1 << i)]
        result = classify(5, faces)
        if result is not None:
            admitted += 1
            kinds.update(item["kind"] for item in result)
    assert admitted == 51 and kinds == {"closed": 15, "wheel": 35}
    assert certificate["hypergraphs_examined"] == 1024
    assert certificate["admitted_hypergraphs"] == admitted
    assert certificate["component_totals_in_admitted_hypergraphs"] == dict(kinds)
    fixtures = {}
    for length in (6, 10, 12, 36):
        fixtures[f"wheel_{length}"] = classify(length + 1, make_wheel(0, list(range(1, length+1))))
    fixtures["vertex_shared_wheels"] = classify(13, make_wheel(0, list(range(1, 7)))
                                               | make_wheel(7, [1, 8, 9, 10, 11, 12]))
    torus = {tuple(sorted(((i+j) % 7 for j in shifts)))
             for i in range(7) for shifts in ((0, 1, 3), (0, 2, 3))}
    fixtures["abstract_torus"] = classify(7, torus)
    assert fixtures == certificate["explicit_abstract_examples"]
    mixed = classify(13, torus | make_wheel(7, [0, 8, 9, 10, 11, 12]))
    assert Counter(item["kind"] for item in mixed) == {"closed": 1, "wheel": 1}
    torus_two = {tuple(sorted(0 if v == 0 else v + 6 for v in face)) for face in torus}
    double_torus = classify(13, torus | torus_two)
    assert len(double_torus) == 2 and all(item == fixtures["abstract_torus"][0] for item in double_torus)
    N, endpoints, full_fans = 37, 2 * 18, 29 * 2
    assert endpoints == N-1 and (N-2) % 2 == 1
    boundary_edges = N * (N-1) // 2
    assert boundary_edges == N * 18 == 666
    common_cap = boundary_edges // (N-1)
    path_radii, min_rim = 4, 6
    assert min_rim > path_radii
    # The q=4 impossibility is proved analytically in the bound review.
    original_cap = path_radii - 1
    arithmetic = {
        "boundary_rim_edges": boundary_edges, "total_path_components": N*18,
        "common_full_wheel_cap": common_cap,
        "common_closed_full_fans_minimum": full_fans-common_cap,
        "original_path_bearing_radii": path_radii, "minimum_rim_length": min_rim,
        "original_full_wheel_cap": original_cap,
        "original_closed_full_fans_minimum": full_fans-original_cap,
    }
    for key, value in arithmetic.items():
        assert certificate[key] == value
    return {"hypergraphs_examined": 1024, "admitted_hypergraphs": admitted,
            "component_totals": dict(kinds), "author_fixtures_reproduced": len(fixtures),
            "additional_vertex_sharing_fixtures": 2, "explicit_normalization_checked": True,
            "exact_arithmetic": arithmetic}


def bound(path, expected):
    data = path.read_bytes()
    actual = sha256(data).hexdigest()
    assert actual == expected, (str(path), actual, expected)
    return {"sha256": actual, "bytes": len(data)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packet", type=Path, default=HERE)
    parser.add_argument("--frozen-root", type=Path, default=HERE.parent,
                        help="Prior math/erdos827 directory; current wheel-code is resolved beside packet first.")
    parser.add_argument("--emit", action="store_true")
    args = parser.parse_args()
    author = {name: bound(args.packet/name, digest) for name, digest in AUTHOR.items()}
    dependencies = {}
    for name, digest in DEPENDENCIES.items():
        local = args.packet.parent/name
        location = local if local.is_file() else args.frozen_root/name
        dependencies[name] = bound(location, digest)
    manifest = json.loads((args.packet/"AUTHOR_MANIFEST.json").read_text())
    for name, entry in manifest["author_files"].items():
        assert author[name] == entry
    for name, digest in manifest["frozen_parent_notes"].items():
        assert dependencies[name]["sha256"] == digest
    certificate = json.loads((args.packet/"CLOSED_COMPONENT_CERTIFICATE.json").read_text())
    result = finite_replay(certificate)
    own = {name: {"sha256": sha256((args.packet/name).read_bytes()).hexdigest(),
                  "bytes": len((args.packet/name).read_bytes())}
           for name in ("INDEPENDENT_CLOSED_COMPONENT_REVIEW.md", "independent_closed_component_review.py")}
    receipt = {
        "status": "PASS_INDEPENDENT_ANALYTIC_AND_FINITE_REVIEW",
        "author_files": author, "frozen_dependencies": dependencies, "reviewer_files": own,
        "method": "Independent disjoint-set link/face incidence, explicit vertex splitting, and analytic proof audit; no author code imports.",
        "finite_results": result,
        "analytic_checks": [
            "Every boundary face-adjacency component is one whole wheel; other components have pair degree two.",
            "Splitting vertex link cycles yields closed triangulated surfaces of Euler characteristic at most zero under minimum degree six.",
            "Endpoint-once gives an even-cycle boundary-rim edge partition of K37, total length 666.",
            "Distinct full boundary wheels have distinct radii; exactly four path-bearing radii excludes q=4, giving q<=3.",
            "The common 36q<=666 budget gives q<=18 for the regrouped profile.",
        ],
        "scope": "Conditional on the actual consistent triple coloring realizing the precise inventory. Counts 55 and 40 are full-fan incidences in closed face-adjacency components, not numbers of components.",
        "not_claimed": ["An equal-circumradius GP realization", "Exclusion of either inventory", "Planar embedding of the normalized surfaces", "Lean acceptance or registered H3 closure"],
    }
    destination = args.packet/"INDEPENDENT_CLOSED_COMPONENT_REVIEW.json"
    if args.emit:
        destination.write_text(json.dumps(receipt, indent=2, sort_keys=True)+"\n")
    else:
        assert json.loads(destination.read_text()) == receipt
    print(json.dumps({"status": receipt["status"], "admitted_hypergraphs": 51,
                      "closed_full_fans_original": 55, "closed_full_fans_regrouped": 40,
                      "review_receipt_sha256": sha256(destination.read_bytes()).hexdigest()}))


if __name__ == "__main__":
    main()
