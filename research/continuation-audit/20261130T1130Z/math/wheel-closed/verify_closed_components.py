#!/usr/bin/env python3
"""Exact local and arithmetic checks; no geometric realization or Lean claim."""
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import argparse
import json


HERE = Path(__file__).resolve().parent


def components(graph):
    left = {v for v in graph if graph[v]}
    answer = []
    while left:
        start = min(left)
        reached, queue = {start}, [start]
        while queue:
            v = queue.pop()
            for w in graph[v] - reached:
                reached.add(w)
                queue.append(w)
        left -= reached
        answer.append(reached)
    return answer


def link_parts(vertices, faces):
    answer = {}
    for a in vertices:
        graph = {v: set() for v in vertices if v != a}
        for face in faces:
            if a in face:
                u, v = (x for x in face if x != a)
                graph[u].add(v)
                graph[v].add(u)
        answer[a] = []
        for part in components(graph):
            degrees = sorted(len(graph[v]) for v in part)
            if len(part) >= 3 and set(degrees) == {2}:
                answer[a].append(("cycle", part))
            elif len(part) == 3 and degrees == [1, 1, 2]:
                answer[a].append(("path2", part))
            else:
                return None
    return answer


def check(vertices, faces):
    local = link_parts(vertices, faces)
    if local is None:
        return None
    faces = sorted(faces)
    pair_faces = defaultdict(list)
    for i, face in enumerate(faces):
        for pair in combinations(face, 2):
            pair_faces[pair].append(i)
    assert all(len(incident) in (1, 2) for incident in pair_faces.values())
    graph = {i: set() for i in range(len(faces))}
    for incident in pair_faces.values():
        if len(incident) == 2:
            i, j = incident
            graph[i].add(j)
            graph[j].add(i)
    groups = components(graph)
    groups += [{i} for i in graph if not graph[i]]
    result = []
    for group in groups:
        chosen = {faces[i] for i in group}
        edges = {pair for face in chosen for pair in combinations(face, 2)}
        boundary = {pair for pair in edges if len(pair_faces[pair]) == 1}
        used = set().union(*(set(face) for face in chosen))
        if boundary:
            center_set = set.intersection(*(set(face) for face in chosen))
            assert len(center_set) == 1
            center = next(iter(center_set))
            rim = {tuple(v for v in face if v != center) for face in chosen}
            assert rim == boundary
            rim_graph = {v: set() for v in used - {center}}
            for u, v in rim:
                rim_graph[u].add(v)
                rim_graph[v].add(u)
            assert all(len(neighbors) == 2 for neighbors in rim_graph.values())
            assert len(components(rim_graph)) == 1
            assert len(rim) == len(chosen)
            result.append({"kind": "wheel", "rim_length": len(rim)})
        else:
            assert all(len(pair_faces[edge]) == 2 for edge in edges)
            normalized_links = link_parts(used, chosen)
            assert normalized_links is not None
            degrees = []
            for parts in normalized_links.values():
                for kind, part in parts:
                    assert kind == "cycle"
                    degrees.append(len(part))
            V, E, F = len(degrees), len(edges), len(chosen)
            assert sum(degrees) == 2 * E and 3 * F == 2 * E
            chi = V - E + F
            if min(degrees) >= 6:
                assert 2 * E >= 6 * V and chi <= 0
            result.append({"kind": "closed", "normalized_vertices": V, "edges": E,
                           "faces": F, "minimum_link_length": min(degrees), "Euler_characteristic": chi})
    return result


def wheel(center, rim):
    return {tuple(sorted((center, rim[i], rim[(i + 1) % len(rim)]))) for i in range(len(rim))}


def run():
    triples = list(combinations(range(5), 3))
    admitted = 0
    counts = Counter()
    for mask in range(1024):
        faces = {face for i, face in enumerate(triples) if mask >> i & 1}
        result = check(set(range(5)), faces)
        if result is not None:
            admitted += 1
            counts.update(item["kind"] for item in result)
    assert admitted == 51
    examples = {}
    for length in (6, 10, 12, 36):
        examples[f"wheel_{length}"] = check(set(range(length + 1)), wheel(0, list(range(1, length + 1))))
        assert examples[f"wheel_{length}"] == [{"kind": "wheel", "rim_length": length}]
    faces = wheel(0, list(range(1, 7))) | wheel(7, [1, 8, 9, 10, 11, 12])
    examples["vertex_shared_wheels"] = check(set(range(13)), faces)
    assert examples["vertex_shared_wheels"] == [{"kind": "wheel", "rim_length": 6}] * 2
    torus = {tuple(sorted((i, (i + a) % 7, (i + b) % 7)))
             for i in range(7) for a, b in ((1, 3), (2, 3))}
    examples["abstract_torus"] = check(set(range(7)), torus)
    assert examples["abstract_torus"] == [{"kind": "closed", "normalized_vertices": 7,
                                          "edges": 21, "faces": 14, "minimum_link_length": 6,
                                          "Euler_characteristic": 0}]
    pairs = 37 * 36 // 2
    paths = 37 * 18
    assert pairs == paths == 666
    common_cap = pairs // 36
    assert common_cap == 18 and 58 - common_cap == 40
    path_radii, min_rim = 4, 6
    assert min_rim > path_radii
    original_cap = path_radii - 1  # The equality exclusion is proved in the note.
    assert original_cap == 3 and 58 - original_cap == 55
    return {"status": "PASS_EXACT_FINITE_SANITY_CHECKS", "hypergraphs_examined": 1024,
            "admitted_hypergraphs": admitted, "component_totals_in_admitted_hypergraphs": dict(counts),
            "explicit_abstract_examples": examples,
            "boundary_rim_edges": pairs, "total_path_components": paths,
            "common_full_wheel_cap": common_cap, "common_closed_full_fans_minimum": 40,
            "original_path_bearing_radii": path_radii, "minimum_rim_length": min_rim,
            "original_full_wheel_cap": original_cap, "original_closed_full_fans_minimum": 55,
            "limits": ["Conditional on actual consistent triple coloring with the stated inventories.",
                       "Closed-surface equal-radius GP realization remains unresolved.",
                       "The equality exclusion q=4 is analytical, not inferred from the finite examples.",
                       "No Lean acceptance or H3 closure claim."]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-certificate", action="store_true")
    args = parser.parse_args()
    result = run()
    path = HERE / "CLOSED_COMPONENT_CERTIFICATE.json"
    if args.write_certificate:
        path.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    else:
        assert json.loads(path.read_text()) == result
    print(json.dumps({"status": result["status"], "admitted_hypergraphs": result["admitted_hypergraphs"],
                      "closed_full_fans_original": 55, "closed_full_fans_regrouped": 40}))


if __name__ == "__main__":
    main()
