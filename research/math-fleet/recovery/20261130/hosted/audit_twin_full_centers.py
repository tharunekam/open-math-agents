#!/usr/bin/env python3
"""Exact ordinary audit of a GP eight-point twin-full-fan example.

This is standard-library integer/rational arithmetic, not a Lean check, a
trusted proof oracle, or a claim about the 37-point no-rainbow hypotheses.
Run from any directory; the script has no inputs and writes no files.
"""

from fractions import Fraction
from itertools import combinations
import json


POINTS = {
    "a": (-39, 0),
    "b": (39, 0),
    "c": (0, 117),
    "d": (0, 13),
    "u": (-69, -72),
    "v": (46, -17),
    "minus_u": (69, 72),
    "minus_v": (-46, 17),
}
RADIUS = 65
A_RELATIVE_CENTERS = ((-63, -16), (33, -56), (52, 39), (56, 33))
BLOCK_ORDER = ("u", "v", "minus_u", "minus_v")


def determinant(matrix):
    if len(matrix) == 1:
        return matrix[0][0]
    return sum(
        (-1) ** column * matrix[0][column]
        * determinant([row[:column] + row[column + 1:] for row in matrix[1:]])
        for column in range(len(matrix))
    )


def distance_sq(p, q):
    return sum((x - y) ** 2 for x, y in zip(p, q))


def oriented_double_area(labels):
    return determinant([[*POINTS[label], 1] for label in labels])


def circle_determinant(labels):
    return determinant([
        [*POINTS[label], sum(x * x for x in POINTS[label]), 1]
        for label in labels
    ])


def radius_sq(labels):
    p, q, s = [POINTS[label] for label in labels]
    area = oriented_double_area(labels)
    assert area != 0
    return Fraction(
        distance_sq(p, q) * distance_sq(q, s) * distance_sq(s, p),
        4 * area * area,
    )


def main():
    assert len(set(POINTS.values())) == 8
    triples = list(combinations(POINTS, 3))
    four_sets = list(combinations(POINTS, 4))
    area_values = [oriented_double_area(labels) for labels in triples]
    circle_values = [circle_determinant(labels) for labels in four_sets]
    assert all(area_values) and all(circle_values)

    a = POINTS["a"]
    assert all(sum(x * x for x in center) == RADIUS ** 2
               for center in A_RELATIVE_CENTERS)
    assert tuple(sum(center[j] for center in A_RELATIVE_CENTERS) for j in (0, 1)) == tuple(-2 * x for x in a)
    for index, label in enumerate(BLOCK_ORDER):
        left = A_RELATIVE_CENTERS[index]
        right = A_RELATIVE_CENTERS[(index + 1) % 4]
        assert tuple(a[j] + left[j] + right[j] for j in (0, 1)) == POINTS[label]

    radius_table = {frozenset(labels): radius_sq(labels) for labels in triples}
    full_links = {}
    for apex, other in (("a", "b"), ("b", "a")):
        vertices = [label for label in POINTS if label != apex]
        edges = [pair for pair in combinations(vertices, 2)
                 if radius_table[frozenset((apex, *pair))] == RADIUS ** 2]
        expected = {
            frozenset((other, "c")), frozenset((other, "d")),
            frozenset(("c", "d")),
            *(frozenset((BLOCK_ORDER[i], BLOCK_ORDER[(i + 1) % 4])) for i in range(4)),
        }
        assert {frozenset(edge) for edge in edges} == expected
        degrees = {label: sum(label in edge for edge in edges) for label in vertices}
        assert len(edges) == 7 and set(degrees.values()) == {2}
        full_links[apex] = {"edges": edges, "degrees": degrees}

    five_sets = list(combinations(POINTS, 5))
    rainbow_fives = [labels for labels in five_sets
                     if len({radius_table[frozenset(triple)]
                             for triple in combinations(labels, 3)}) == 10]
    witness = rainbow_fives[0] if rainbow_fives else None
    print(json.dumps({
        "status": "exact_ordinary_arithmetic_passed",
        "lean_check": False,
        "points": POINTS,
        "radius": RADIUS,
        "general_position": {
            "triples_checked": len(triples),
            "minimum_absolute_double_area": min(map(abs, area_values)),
            "four_sets_checked": len(four_sets),
            "minimum_absolute_circle_determinant": min(map(abs, circle_values)),
        },
        "full_links": full_links,
        "five_sets_checked": len(five_sets),
        "rainbow_five_count": len(rainbow_fives),
        "rainbow_witness": witness,
        "rainbow_witness_squared_radii": [
            {"triangle": triple, "value": str(radius_table[frozenset(triple)])}
            for triple in combinations(witness, 3)
        ] if witness else [],
    }, indent=2))


if __name__ == "__main__":
    main()
