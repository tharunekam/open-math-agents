#!/usr/bin/env python3
"""Exact finite sanity checks for the conditional wheel/code lemma.

No Lean or geometric realization is claimed. No remote access is performed.
By default the existing certificate is compared, never rewritten.
"""
from __future__ import annotations

import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent


def parity(x: int) -> int:
    return x.bit_count() & 1


def rank(words: list[int]) -> int:
    pivots = {}
    for word in words:
        while word:
            lead = word.bit_length() - 1
            if lead in pivots:
                word ^= pivots[lead]
            else:
                pivots[lead] = word
                break
    return len(pivots)


def span(basis: list[int]) -> tuple[int, ...]:
    words = [0]
    for word in basis:
        words += [word ^ old for old in words]
    assert len(set(words)) == len(words)
    return tuple(sorted(words))


def links(n: int, faces: set[tuple[int, int, int]]):
    result = []
    for apex in range(n):
        graph = {v: set() for v in range(n) if v != apex}
        for face in faces:
            if apex in face:
                u, v = (x for x in face if x != apex)
                graph[u].add(v)
                graph[v].add(u)
        unseen = {v for v in graph if graph[v]}
        components = []
        while unseen:
            seed = min(unseen)
            vertices, queue = {seed}, [seed]
            while queue:
                v = queue.pop()
                for w in graph[v] - vertices:
                    vertices.add(w)
                    queue.append(w)
            unseen -= vertices
            degrees = sorted(len(graph[v]) for v in vertices)
            if len(vertices) >= 3 and set(degrees) == {2}:
                kind, middle = "cycle", None
            elif len(vertices) == 3 and degrees == [1, 1, 2]:
                kind = "path2"
                middle = next(v for v in vertices if len(graph[v]) == 2)
            else:
                return None
            edges = {tuple(sorted((v, w))) for v in vertices for w in graph[v]}
            components.append((kind, vertices, middle, edges))
        result.append(components)
    return result


def check_wheel_columns(n: int, faces: set[tuple[int, int, int]]):
    local = links(n, faces)
    if local is None:
        return None
    pair_degree = Counter(pair for face in faces for pair in combinations(face, 2))
    assert all(degree in (1, 2) for degree in pair_degree.values())
    middle = [[0] * n for _ in range(n)]
    column = [[0] * n for _ in range(n)]
    cycles = boundary_cycles = paths = 0
    for apex, components in enumerate(local):
        for kind, vertices, center, edges in components:
            if kind == "path2":
                middle[apex][center] += 1
                paths += 1
            else:
                cycles += 1
                boundary = [pair_degree[edge] == 1 for edge in edges]
                # Once one rim edge is boundary, propagation makes all of them so.
                assert not any(boundary) or all(boundary)
                if all(boundary):
                    boundary_cycles += 1
                    for v in vertices:
                        column[v][apex] += 1
    assert middle == column
    return {"vertices": n, "faces": len(faces), "path_components": paths,
            "cycle_components": cycles, "boundary_cycles": boundary_cycles,
            "boundary_pairs": sum(degree == 1 for degree in pair_degree.values())}


def wheel(center: int, rim: list[int]) -> set[tuple[int, int, int]]:
    return {tuple(sorted((center, rim[i], rim[(i + 1) % len(rim)]))) for i in range(len(rim))}


def graph_checks():
    triples = list(combinations(range(5), 3))
    valid = 0
    for mask in range(1 << len(triples)):
        faces = {face for i, face in enumerate(triples) if mask >> i & 1}
        result = check_wheel_columns(5, faces)
        valid += result is not None
    explicit = {}
    for length in (6, 10, 12, 36):
        result = check_wheel_columns(length + 1, wheel(0, list(range(1, length + 1))))
        assert result["path_components"] == length and result["boundary_cycles"] == 1
        explicit[f"wheel_{length}"] = result
    faces = wheel(0, list(range(1, 7))) | wheel(0, list(range(7, 13)))
    explicit["two_wheels_common_center"] = check_wheel_columns(13, faces)
    faces = wheel(0, list(range(1, 7))) | wheel(7, [1, 8, 9, 10, 11, 12])
    explicit["two_wheels_common_rim_vertex"] = check_wheel_columns(13, faces)
    torus = {tuple(sorted((i, (i + a) % 7, (i + b) % 7)))
             for i in range(7) for a, b in ((1, 3), (2, 3))}
    result = check_wheel_columns(7, torus)
    assert result == {"vertices": 7, "faces": 14, "path_components": 0,
                      "cycle_components": 7, "boundary_cycles": 0, "boundary_pairs": 0}
    explicit["abstract_closed_torus"] = result
    assert all(value is not None for value in explicit.values())
    return {"five_vertex_hypergraphs_examined": 1024,
            "five_vertex_hypergraphs_meeting_link_hypothesis": valid,
            "explicit_abstract_families": explicit,
            "scope": "Local column lemma only; these are not full GP37 triple colorings."}


def code_checks():
    allowed = [x for x in range(1, 256) if x.bit_count() in (4, 6, 8)]
    codes = {(0,)}
    summary = {}
    for dimension in range(1, 5):
        extended = set()
        for code in codes:
            for v in allowed:
                if v in code or any(parity(v & x) for x in code):
                    continue
                if any((x ^ v).bit_count() not in (4, 6, 8) for x in code):
                    continue
                extended.add(tuple(sorted(code + tuple(x ^ v for x in code))))
        codes = extended
        distributions = Counter(tuple(sorted(Counter(x.bit_count() for x in code).items())) for code in codes)
        if dimension >= 3:
            assert all(all(x.bit_count() != 6 for x in code) for code in codes)
        summary[str(dimension)] = {
            "codes": len(codes),
            "weight_distributions": [
                {"weights": {str(weight): count for weight, count in distribution}, "codes": count}
                for distribution, count in sorted(distributions.items())
            ],
        }
        if dimension == 2:
            patterns = Counter()
            for code in codes:
                f, g = code[1:3]
                counts = Counter(((f >> i) & 1, (g >> i) & 1) for i in range(8))
                pattern = tuple(sorted((counts[1, 0], counts[0, 1], counts[1, 1])))
                patterns[pattern] += 1
            assert patterns == {(2, 2, 2): 420, (0, 4, 4): 35, (2, 2, 4): 210}
            summary["two_bit_patterns"] = {",".join(map(str, pattern)): count for pattern, count in sorted(patterns.items())}
    assert [summary[str(d)]["codes"] for d in (2, 3, 4)] == [665, 345, 30]
    return summary


PROJECTION = [
    [0, 0, 0, 1, 0, 1, 1, 0],
    [0, 0, 0, 1, 0, 1, 0, 1],
    [0, 1, 0, 0, 0, 1, 1, 0],
    [0, 1, 0, 0, 0, 1, 0, 1],
    [0, 1, 1, 0, 0, 0, 0, 1],
    [0, 1, 1, 0, 0, 0, 1, 0],
    [0, 0, 1, 1, 0, 0, 0, 1],
    [0, 0, 1, 1, 0, 0, 1, 0],
]


def matrix_checks():
    ones = (1 << 37) - 1
    hamming_basis = [255, 170, 204, 240]
    hamming = span(hamming_basis)
    p_rows = [sum(entry << j for j, entry in enumerate(row)) for row in PROJECTION]
    p_columns = [sum(PROJECTION[i][j] << i for i in range(8)) for j in range(8)]
    assert all(column in hamming for column in p_columns)
    assert all(sum(parity(row & h) << i for i, row in enumerate(p_rows)) == h for h in hamming)
    # A consists of positions0..28; B consists of29..36. Add one A-column
    # supported on all eight B positions so every row has even parity.
    matrix_rows = [0] * 29 + [(row << 29) | 1 for row in p_rows]
    matrix_columns = [sum(((row >> j) & 1) << i for i, row in enumerate(matrix_rows)) for j in range(37)]
    assert all(not (row >> i & 1) for i, row in enumerate(matrix_rows))
    assert all(parity(row) == 0 for row in matrix_rows)
    assert all(parity(column) == 0 for column in matrix_columns)
    reports = []
    for basis in (hamming_basis, hamming_basis[1:]):
        h_words = [h << 29 for h in span(basis)]
        constraints = [ones] + [h << 29 for h in basis]
        w_rank = 37 - rank(constraints)
        assert w_rank in (32, 33)
        assert all(parity(h & g) == 0 for h in h_words for g in h_words)
        assert all(all(parity(column & q) == 0 for q in constraints) for column in matrix_columns)
        assert all(sum(parity(row & h) << i for i, row in enumerate(matrix_rows)) == h for h in h_words)
        full_rows = [ones ^ (1 << a) for a in range(29)]
        assert rank(full_rows) == 29
        assert all(all(parity(row & q) == 0 for q in constraints) for row in full_rows)
        reports.append({"rank_W": w_rank, "dimension_H": len(basis), "H_basis_on_B": basis,
                        "all_29_full_fan_rows_in_W": True, "column_identity_modulo_W": True,
                        "I_acts_identically_on_H": True})
    return {"projection_on_B": PROJECTION, "additional_A_column": 0,
            "construction": "All A rows zero; B rows are projection shifted29, with bit0 added.",
            "zero_diagonal": True, "even_row_and_column_sums": True, "witnesses": reports,
            "scope": "Binary identities only; no integer path-count, cycle-partition or geometric realization claim."}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-certificate", action="store_true")
    args = parser.parse_args()
    certificate = {
        "status": "PASS_EXACT_FINITE_SANITY_CHECKS",
        "claim": "Actual triple-color consistency plus the stated link inventory forces H self-orthogonal.",
        "graph_checks": graph_checks(), "code_checks": code_checks(), "binary_matrix_limits": matrix_checks(),
        "not_claimed": ["GP37 realization", "complete triangle coloring with the prescribed inventories", "Erdos827 H3 solved", "Lean kernel acceptance"],
    }
    path = HERE / "WHEEL_CODE_CERTIFICATE.json"
    if args.write_certificate:
        path.write_text(json.dumps(certificate, indent=2, sort_keys=True) + "\n")
    else:
        assert json.loads(path.read_text()) == certificate
    print(json.dumps({"status": certificate["status"],
                      "local_hypergraphs": certificate["graph_checks"]["five_vertex_hypergraphs_meeting_link_hypothesis"],
                      "codes_dim_2_3_4": [certificate["code_checks"][str(d)]["codes"] for d in (2, 3, 4)],
                      "remaining_binary_ranks": [32, 33]}))


if __name__ == "__main__":
    main()
