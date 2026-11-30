#!/usr/bin/env python3
"""Exact arithmetic audit for the ordinary canonical-conic shadow packet.

This verifies the stated scalar/moment data, not a global hypergraph
realization or a geometric configuration. No external packages are used.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb
import json


def conic_charges():
    checked = 0
    maxima = [None, None]
    maximizers = [[], []]
    for s in range(4, 38):
        for p in range(2, s // 2 + 1):
            pairs = comb(p, 2)
            mixed = p * (comb(s - 2, 3) - (p - 1) * (s - 4))
            assert mixed >= 0
            ratios = [6 * (s - 4) - 2 * Fraction(comb(s - 2, 3), p - 1),
                      5 * (s - 4) - Fraction(comb(s - 2, 3), p - 1)]
            for i, ratio in enumerate(ratios):
                if maxima[i] is None or ratio > maxima[i]:
                    maxima[i], maximizers[i] = ratio, [[s, p]]
                elif ratio == maxima[i]:
                    maximizers[i].append([s, p])
            for q in range(pairs + 1):
                bound = 4 * (s - 4) * q
                assert 3 * bound <= 32 * q + 3 * mixed
                assert 2 * bound <= 32 * q + mixed
                checked += 1
    assert maxima == [Fraction(32, 3), Fraction(16)]
    assert maximizers == [[[8, 4]], [[10, 5], [12, 6]]]
    return {"integer_cases": checked, "maxima": list(map(str, maxima)),
            "maximizers": maximizers}


def coefficients_and_packing():
    R = 864 * 61 - 46620
    assert R == 6084
    assert 60 * R - (72 * 11322 - 466200) == 16056
    assert 60 * (50 - Fraction(32, 3)) - 140 - 72 == 2148
    assert 60 * (50 - Fraction(32, 3)) - 40 - 72 == 2248
    assert 60 * (50 - 16) - 40 - 72 == 1928
    assert 35 * (50 - Fraction(32, 3)) - 48 - 20 == Fraction(3926, 3)
    assert 35 * 19 - 24 == 641
    assert 35 * 226 - 240 == 7670
    assert 39 - 35 == 4
    assert 3 * (35 * R - 193806) == 57402
    assert 2148 * 8 > 16056
    assert 60 * 267 <= 16056 < 60 * 268
    assert 266 % 2 == 0 and 267 % 2 == 1
    assert comb(5, 2) > 7
    assert 2 * 7 // 3 == 4
    partial_values = []
    for k in range(6):
        thin_mass = 630 - 35 * k
        residue = thin_mass % 12
        assert residue == 6 + k
        value = 59 * k + residue * (12 - residue) - 36
        assert value == 59 * k - k * k
        assert (thin_mass - residue) % 12 == 0
        partial_values.append(value)
    assert partial_values == [0, 58, 114, 168, 220, 270]
    assert all((36 - m) * (m + 24) >= 116 for m in range(13, 35))
    assert 270 > 266
    assert 61 - 4 == 57
    assert 564 - 24 * 12 == 276 > 266
    return {"partial_loss_values_J_0_to_5": partial_values,
            "G_even_upper_bound": 266, "x_upper_bound": 7,
            "full_six_upper_bound": 4, "minimum_full_pairs": 57,
            "minimum_extra_triangles": 13}


def integer_profile():
    d, A, K, H, F, Z = 11322, 22644, 61, 2910, 264, 0
    G = F + 2 * Z
    x = y = delta = B = f6 = U = V = 0
    M = [109137, 313831, 0, 0, 4850, 8079]
    n_counts = {5: 1332, 6: 6438}
    w_counts = {3: 4893, 4: 6429}
    L = sum(comb(w, 2) * count for w, count in w_counts.items())
    E1, phi = 307518, 21978
    assert sum(M) == comb(37, 5)
    assert sum(j * count for j, count in enumerate(M)) == 33 * d
    assert sum(comb(j, 2) * count for j, count in enumerate(M)) == 109890
    assert M[0] + 25 * d - 389277 == H
    assert A == 2 * d + 2 * x + 10 * y and A + delta == 22644
    assert 5 * H == 2 * U + 3 * M[2] + 4 * M[3] + 3 * M[4]
    assert 10 * M[5] == 20 * d - 116550 + U - M[2] - 3 * M[3] - 6 * M[4]
    assert sum(n_counts.values()) == comb(37, 3)
    assert sum(n * c for n, c in n_counts.items()) == 4 * d
    assert sum(comb(n, 2) * c for n, c in n_counts.items()) == 109890
    third = sum(comb(n, 3) * c for n, c in n_counts.items())
    assert third == 142080
    assert sum(((n - 5) * (n - 6) // 2) * c for n, c in n_counts.items()) == U
    assert sum(((n - 5) * (n - 6) // 2) * (52 - n) * c
               for n, c in n_counts.items()) == V
    assert V >= 18 * U
    assert sum(w_counts.values()) == d
    assert sum(w * c for w, c in w_counts.items()) == 5 * M[5]
    assert L == 53253
    assert L >= 15 * M[5] - 6 * d
    assert L >= 20 * M[5] - 10 * d
    assert 2 * (L - 15 * f6) <= 2 * M[2] + 8 * M[3] + 24 * M[4] + 31 * U
    assert 3 * third + 60 * f6 >= 8 * L
    assert 120 * H + 60 * f6 >= 72 * d - 466200 + 60 * M[2] + 60 * M[3] + V
    assert F + E1 == 255078 + 864 * K
    assert 2 * M[0] + 4 * A + phi <= E1 + 23310 + 12 * y
    assert phi == 21978 - 2 * delta - 12 * y - B + 2 * Z
    assert 2 * H + G + 19 * delta + 226 * y <= 6084 + B - 50 * x
    assert 3 * B <= 32 * x + 3 * M[3]
    assert 2 * B <= 32 * x + M[3]
    assert 3 * f6 <= 2 * x
    assert 2248 * x + 60 * G + 1104 * delta + 13200 * y + 60 * M[2] + V <= 16056
    assert (1928 * x + 60 * G + 1104 * delta + 13200 * y
            + 60 * M[2] + 30 * M[3] + V <= 16056)
    assert (3926 * x + 1923 * delta + 23010 * y
            + 105 * G + 111 * M[2] + 12 * M[3] <= 57402)
    return M, third, L


def six_graph_profile(M, third, L):
    all_edges = set(combinations(range(6), 2))
    types = [
        ("K6_minus_edge", 8875, all_edges - {(0, 1)}),
        ("K6_minus_two_matching_edges", 3, all_edges - {(0, 1), (2, 3)}),
        ("K6_minus_perfect_matching", 3, all_edges - {(0, 1), (2, 3), (4, 5)}),
        ("K5_with_pendant", 2, set(combinations(range(5), 2)) | {(0, 5)}),
        ("K14_and_isolate", 137412, {(0, i) for i in range(1, 5)}),
        ("K15", 223020, {(0, i) for i in range(1, 6)}),
        ("perfect_matching", 1396307, {(0, 1), (2, 3), (4, 5)}),
        ("empty", 559162, set()),
    ]
    degrees = Counter()
    triangles = full_pairs = full_six = edges = total = 0
    report = []
    for name, count, graph in types:
        assert count >= 0
        local_degree = [sum(v in e for e in graph) for v in range(6)]
        local_triangles = sum(all(e in graph for e in combinations(t, 2))
                              for t in combinations(range(6), 3))
        full_faces = local_degree.count(5)
        for degree in local_degree:
            degrees[degree] += count
        triangles += count * local_triangles
        full_pairs += count * comb(full_faces, 2)
        full_six += count * (len(graph) == 15)
        edges += count * len(graph)
        total += count
        report.append({"name": name, "multiplicity": count,
                       "degrees": sorted(local_degree),
                       "triangles": local_triangles,
                       "full_five_pairs": comb(full_faces, 2)})
    assert total == comb(37, 6)
    assert [degrees[j] for j in range(6)] == [32 * m for m in M]
    assert triangles == third and full_pairs == L and full_six == 0
    assert edges == comb(33, 2) * 11322
    return {"six_sets": total, "degree_counts": dict(sorted(degrees.items())),
            "triangles": triangles, "full_five_pairs": full_pairs,
            "full_six": full_six, "types": report}


def local_partitions():
    partitions = []
    for a in range(37):
        dense = 1 if a < 13 else 2
        residual = [2, 2, 2] if a < 11 else [6]
        twelves = (630 - 36 * dense - sum(residual)) // 12
        parts = [36] * dense + [12] * twelves + residual
        assert sum(parts) == 630 and all(1 <= m <= 36 for m in parts)
        partitions.append(parts)
    all_parts = Counter(m for parts in partitions for m in parts)
    assert all_parts == {36: 61, 12: 1741, 6: 26, 2: 33}
    assert sum(m * count for m, count in all_parts.items()) == 23310
    partner = sum(m * (m - 1) * count for m, count in all_parts.items())
    assert partner == 307518
    loss = 0
    for parts in partitions:
        thin = sum(m * (12 - m) for m in parts if m <= 12)
        dense = sum((36 - m) * (m + 24) for m in parts if m >= 13)
        assert thin + dense >= 36
        loss += thin + dense - 36
    assert loss == 264
    return {"apices": len(partitions), "fiber_counts": dict(sorted(all_parts.items())),
            "partner_count": partner, "packing_slack": loss}


def main():
    charges = conic_charges()
    bounds = coefficients_and_packing()
    M, third, L = integer_profile()
    graphs = six_graph_profile(M, third, L)
    partitions = local_partitions()
    print(json.dumps({"status": "PASS_EXACT_SCALAR_AND_MOMENT_AUDIT",
                      "geometric_or_global_realization_claim": False,
                      "conic_charge_checks": charges,
                      "bounds": bounds,
                      "witness_G": 264,
                      "six_graph_histogram": graphs,
                      "local_partitions": partitions},
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
