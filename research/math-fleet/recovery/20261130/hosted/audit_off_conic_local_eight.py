#!/usr/bin/env python3
"""Exact local counterexample to propagation from only eight-point data.

IMPORTANT: each apex has six edges, not a full seven-edge link on this set.
This is NOT a counterexample under completed global twin-fullness.

SymPy performs exact rational/algebraic-number operations and real-root
isolation. No floating-point arithmetic, external inputs, or file writes.
This ordinary audit is not a Lean certificate.
"""

from collections import Counter
from itertools import combinations
import json
import sympy as sp


T_SYMBOL = sp.Symbol("t")
POLYNOMIAL = sp.Poly(
    614953 * T_SYMBOL**6 - 87036768 * T_SYMBOL**5
    + 2942017848 * T_SYMBOL**4 + 15938077428 * T_SYMBOL**3
    - 342808260912 * T_SYMBOL**2 + 3352240073520 * T_SYMBOL
    + 17546330279556,
    T_SYMBOL,
    domain=sp.QQ,
)


def main():
    assert POLYNOMIAL.is_irreducible
    assert POLYNOMIAL.count_roots(-sp.oo, -13) == 0
    assert POLYNOMIAL.count_roots(-13, -12) == 1
    assert POLYNOMIAL.count_roots(-sp.oo, sp.oo) == 2
    root = sp.CRootOf(POLYNOMIAL.as_expr(), 0)
    assert root.is_real and bool(-13 < root) and bool(root < -12)
    field = sp.QQ.algebraic_field(root)
    t = field.unit
    s = (
        29653 * t**3 + 1971216 * t**2 + 67623660 * t + 707912946
    ) / (129168 * t * (t - 26))

    points = {
        name: tuple(field.convert(x) for x in point)
        for name, point in {
            "a": (-39, 0), "b": (39, 0),
            "u": (-69, -72), "minus_u": (69, 72),
            "v": (46, -17), "minus_v": (-46, 17),
        }.items()
    }
    points["c"] = (s, t)
    points["d"] = (-s, -t)
    zero, one = field.zero, field.one

    def determinant(matrix):
        if len(matrix) == 1:
            return matrix[0][0]
        return sum(
            ((-1)**j * matrix[0][j]
             * determinant([row[:j] + row[j + 1:] for row in matrix[1:]])
             for j in range(len(matrix))),
            zero,
        )

    def norm_sq(point):
        return sum((x * x for x in point), zero)

    def distance_sq(p, q):
        return norm_sq(tuple(x - y for x, y in zip(p, q)))

    def area(labels):
        return determinant([[*points[label], one] for label in labels])

    def radius_sq(labels):
        p, q, z = [points[label] for label in labels]
        double_area = area(labels)
        assert double_area != zero
        return (distance_sq(p, q) * distance_sq(p, z) * distance_sq(q, z)
                / (4 * double_area * double_area))

    assert s*s + t*t - 104*t - 1521 == zero
    rho = s*s + t*t
    cross = -72*s + 69*t
    assert rho * (9945 - rho)**2 + 4*(rho - 4225)*cross**2 == zero
    assert 23*s*s + 9*s*t - 23*t*t - 34983 != zero

    triples = list(combinations(points, 3))
    four_sets = list(combinations(points, 4))
    assert all(area(labels) != zero for labels in triples)
    assert all(determinant([
        [*points[label], norm_sq(points[label]), one] for label in labels
    ]) != zero for labels in four_sets)

    radius_table = {frozenset(labels): radius_sq(labels) for labels in triples}
    four_partitions = Counter()
    for labels in four_sets:
        multiplicities = Counter(tuple(radius_table[frozenset(triple)].to_list())
                                 for triple in combinations(labels, 3))
        four_partitions[tuple(sorted(multiplicities.values()))] += 1
    target = field.convert(4225)
    for labels in (("a", "b", "c"), ("a", "b", "d"),
                   ("c", "d", "u"), ("c", "d", "minus_u")):
        assert radius_table[frozenset(labels)] == target

    five_sets = list(combinations(points, 5))
    distinct_histogram = {}
    for labels in five_sets:
        values = {tuple(radius_table[frozenset(triple)].to_list())
                  for triple in combinations(labels, 3)}
        assert len(values) < 10
        distinct_histogram[len(values)] = distinct_histogram.get(len(values), 0) + 1

    link_data = {}
    for apex, other in (("a", "b"), ("b", "a")):
        vertices = [label for label in points if label != apex]
        edges = [pair for pair in combinations(vertices, 2)
                 if radius_table[frozenset((apex, *pair))] == target]
        degrees = {label: sum(label in edge for edge in edges) for label in vertices}
        assert len(edges) == 6
        assert degrees["c"] == degrees["d"] == 1
        assert all(degrees[label] == 2 for label in vertices if label not in ("c", "d"))
        link_data[apex] = {"edges": edges, "degrees": degrees, "full_on_eight": False}

    extra_triangles = [labels for labels in triples
                       if "a" not in labels and "b" not in labels
                       and radius_table[frozenset(labels)] == target]
    assert {frozenset(labels) for labels in extra_triangles} == {
        frozenset(("c", "d", "u")), frozenset(("c", "d", "minus_u"))
    }

    print(json.dumps({
        "status": "exact_ordinary_local_algebra_passed",
        "lean_check": False,
        "sympy_version": sp.__version__,
        "irreducible_polynomial_coefficients": [int(x) for x in POLYNOMIAL.all_coeffs()],
        "chosen_real_root_interval": [-13, -12],
        "number_field_degree": field.mod.degree(),
        "circle_and_target_radius_equations": "exactly_zero",
        "completion_pair_off_canonical_conic": True,
        "nonzero_triangle_determinants": len(triples),
        "nonzero_circle_determinants": len(four_sets),
        "four_face_radius_multiplicity_partitions": {
            ",".join(map(str, partition)): count for partition, count in four_partitions.items()
        },
        "five_subsets_checked": len(five_sets),
        "rainbow_five_count": 0,
        "distinct_squared_radius_count_histogram": distinct_histogram,
        "apex_links": link_data,
        "radius65_triangles_avoiding_both_apices": extra_triangles,
        "scope": "The apex links have six edges and are NOT full on eight points. No completed global twin-full counterexample is asserted.",
    }, indent=2))


if __name__ == "__main__":
    main()
