#!/usr/bin/env python3
"""Exact finite checks for the ordinary W08 third-shadow argument.

This is not a Lean proof or a verification of the geometric inputs.
It uses no external package, solver, network, or repository mutation.
"""

from itertools import combinations
from math import comb
import json


def graph_check():
    edges = list(combinations(range(6), 2))
    triangles = list(combinations(range(6), 3))
    edge_index = {edge: i for i, edge in enumerate(edges)}
    triangle_masks = [
        sum(1 << edge_index[e] for e in combinations(t, 2))
        for t in triangles
    ]
    minimum_slack = None
    equality_cases = 0
    for mask in range(1 << len(edges)):
        degrees = [0] * 6
        for i, (a, b) in enumerate(edges):
            if mask & (1 << i):
                degrees[a] += 1
                degrees[b] += 1
        full_faces = degrees.count(5)
        triangle_count = sum(mask & t == t for t in triangle_masks)
        complete = mask == (1 << len(edges)) - 1
        slack = 3 * triangle_count + 60 * complete - 8 * comb(full_faces, 2)
        assert slack >= 0, (mask, degrees, triangle_count, slack)
        minimum_slack = slack if minimum_slack is None else min(minimum_slack, slack)
        equality_cases += slack == 0
    return {"graphs": 1 << len(edges), "minimum_slack": minimum_slack,
            "equality_cases": equality_cases}


def polynomial_check():
    for n in range(35):
        numerator = (n - 5) * (n - 6)
        assert numerator % 2 == 0
        u = numerator // 2
        assert u >= 0
        assert 3 * comb(n, 3) == 30 * n - 120 + u * (n + 8)
        assert u * (52 - n) >= 0
    assert 37 * 36 * 35 // 6 == 7770
    assert 864 * 61 - 46620 == 6084
    assert 60 * 6084 - (72 * 11322 - 466200) == 16056
    # Sum (8) with sixteen copies of (4), including the cancelling x.
    # Coordinate order: G, delta, y, M2, M3, V52, x, RHS.
    third = (60, 1104, 13200, 60, 0, 1, -32, 16056)
    charge = (35, 641, 7670, 37, 4, 0, 2, 19134)
    combined = tuple(a + 16 * b for a, b in zip(third, charge))
    assert combined == (620, 11360, 135920, 652, 64, 1, 0, 322200)
    assert 620 * 519 <= 322200 < 620 * 520
    return {"degrees": 35, "combined_coefficients": combined,
            "G_upper_bound": 519}


def local_partition_check():
    # Each singleton class supplies at least one isolated triangle vertex.
    # Other isolated vertices only increase the actual G.
    cost = {
        m: m * (12 - m) + 2 * (m == 1) if m <= 12
        else (36 - m) * (m + 24)
        for m in range(1, 37)
    }
    infinity = 10**9
    best = [0] + [infinity] * 630
    for mass in range(1, 631):
        best[mass] = min(best[mass - m] + cost[m]
                         for m in range(1, min(36, mass) + 1))
    lower = {m: cost[m] + best[630 - m] - 36 for m in range(3, 7)}
    assert lower == {3: 18, 4: 16, 5: 12, 6: 0}
    assert best[630] - 36 == 0
    return lower


def extra_triangle_check(lower):
    results = {}
    for count in range(3):
        minimum = 10**9
        witness = None
        for intersection in ([0] if count < 2 else range(3)):
            single = 3 * count - 2 * intersection
            # u completion vertices receive two incidences; v receive one.
            for u in range(min(intersection, 2) + 1):
                for v in range(min(single, 2 - u) + 1):
                    ordinary_double = intersection - u
                    ordinary_single = single - v
                    assert ordinary_double + ordinary_single <= 33
                    value = ((2 - u - v) * lower[3] + v * lower[4]
                             + u * lower[5]
                             + (33 - ordinary_double - ordinary_single) * lower[4]
                             + ordinary_single * lower[5]
                             + ordinary_double * lower[6])
                    if value < minimum:
                        minimum = value
                        witness = [intersection, u, v]
        results[count] = {"minimum_G": minimum, "overlap_case": witness}
    assert [results[k]["minimum_G"] for k in range(3)] == [564, 552, 524]
    assert all(result["minimum_G"] > 519 for result in results.values())
    return results


def main():
    graphs = graph_check()
    polynomials = polynomial_check()
    local = local_partition_check()
    overlap = extra_triangle_check(local)
    print(json.dumps({"status": "PASS_EXACT_FINITE_AUDIT",
                      "six_vertex_graphs": graphs,
                      "polynomial_and_elimination": polynomials,
                      "local_G_minima": local,
                      "extra_triangle_cases": overlap},
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
