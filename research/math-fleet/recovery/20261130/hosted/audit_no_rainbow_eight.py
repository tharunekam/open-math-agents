#!/usr/bin/env python3
"""Exact ordinary audit of eight GP points with twin full fans and no rainbow5.

The points are (t,1/t). The parameter v is positive with V=v^2 the larger
root of 117 V^2 - 281 V + 52. Every radius-square calculation is in the
irreducible quadratic field Q[V]. No floating-point arithmetic, external
packages, input files, writes, or Lean/trusted evaluation is used.
"""

from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt
import json


TRACE = F(281, 117)
NORM = F(52, 117)


@dataclass(frozen=True)
class Quadratic:
    a: F = F(0)
    b: F = F(0)

    @staticmethod
    def coerce(value):
        return value if isinstance(value, Quadratic) else Quadratic(F(value))

    def __add__(self, other):
        other = self.coerce(other)
        return Quadratic(self.a + other.a, self.b + other.b)

    __radd__ = __add__

    def __mul__(self, other):
        other = self.coerce(other)
        return Quadratic(
            self.a * other.a - NORM * self.b * other.b,
            self.a * other.b + self.b * other.a + TRACE * self.b * other.b,
        )

    __rmul__ = __mul__

    def inverse(self):
        norm = self.a * self.a + TRACE * self.a * self.b + NORM * self.b * self.b
        assert norm != 0
        return Quadratic((self.a + TRACE * self.b) / norm, -self.b / norm)

    def __truediv__(self, other):
        return self * self.coerce(other).inverse()

    def encode(self):
        return {"constant": str(self.a), "V_coefficient": str(self.b)}


# Each parameter is coefficient * v^exponent, with exponent zero or one.
PARAMETERS = {
    "a": (F(1), 0),
    "b": (F(-1), 0),
    "u": (F(3, 2), 0),
    "minus_u": (F(-3, 2), 0),
    "v": (F(1), 1),
    "minus_v": (F(-1), 1),
    "c": (F(2), 0),
    "d": (F(1, 2), 0),
}
ANTIPODAL_PAIRS = (("a", "b"), ("u", "minus_u"), ("v", "minus_v"))
RADIUS_SQUARE = Quadratic(F(25, 8))


def polynomial(value):
    return 117 * value * value - 281 * value + 52


def parameter_square(label):
    coefficient, exponent = PARAMETERS[label]
    return Quadratic(coefficient * coefficient, 0) if exponent == 0 else Quadratic(0, coefficient * coefficient)


def radius_square(labels):
    a, b, c = [parameter_square(label) for label in labels]
    return ((1 + a * b) * (1 + a * c) * (1 + b * c)) / (4 * a * b * c)


def product_ne_one(labels):
    coefficient = F(1)
    exponent = 0
    for label in labels:
        scalar, power = PARAMETERS[label]
        coefficient *= scalar
        exponent += power
    assert coefficient != 0 and exponent in (0, 1, 2)
    if exponent == 0:
        assert coefficient != 1
    elif exponent == 1:
        # An equality would give v=1/coefficient and hence this rational V.
        assert polynomial((1 / coefficient) ** 2) != 0
    else:
        # An equality would give the rational value V=1/coefficient.
        assert polynomial(1 / coefficient) != 0
    return exponent


def main():
    discriminant = 281 * 281 - 4 * 117 * 52
    assert discriminant == 54625 and isqrt(discriminant) ** 2 != discriminant
    assert polynomial(F(2)) == -42 and polynomial(F(9, 4)) == F(193, 16)
    assert F(281, 234) < 2  # The quadratic is increasing on [2,9/4].
    V = Quadratic(0, 1)
    assert V * V == Quadratic(-NORM, TRACE)
    assert V * V.inverse() == Quadratic(1)

    assert len(set(PARAMETERS.values())) == 8
    assert all(coefficient != 0 for coefficient, _ in PARAMETERS.values())
    four_sets = list(combinations(PARAMETERS, 4))
    product_cases = [product_ne_one(labels) for labels in four_sets]
    radius_table = {frozenset(labels): radius_square(labels)
                    for labels in combinations(PARAMETERS, 3)}

    core = ("a", "b", "c", "d")
    assert all(radius_table[frozenset(labels)] == RADIUS_SQUARE
               for labels in combinations(core, 3))
    assert all(radius_table[frozenset(labels)] == RADIUS_SQUARE
               for labels in product(*ANTIPODAL_PAIRS))

    full_links = {}
    for apex, other in (("a", "b"), ("b", "a")):
        vertices = [label for label in PARAMETERS if label != apex]
        edges = [pair for pair in combinations(vertices, 2)
                 if radius_table[frozenset((apex, *pair))] == RADIUS_SQUARE]
        expected = {
            frozenset((other, "c")), frozenset((other, "d")),
            frozenset(("c", "d")),
            *(frozenset(pair) for pair in product(ANTIPODAL_PAIRS[1], ANTIPODAL_PAIRS[2])),
        }
        assert {frozenset(edge) for edge in edges} == expected
        degrees = {label: sum(label in edge for edge in edges) for label in vertices}
        assert len(edges) == 7 and set(degrees.values()) == {2}
        full_links[apex] = {"edges": edges, "degrees": degrees}

    five_sets = list(combinations(PARAMETERS, 5))
    with_pair = 0
    histogram = {}
    for labels in five_sets:
        values = {radius_table[frozenset(triple)] for triple in combinations(labels, 3)}
        assert len(values) < 10
        histogram[len(values)] = histogram.get(len(values), 0) + 1
        if any(set(pair) <= set(labels) for pair in ANTIPODAL_PAIRS):
            with_pair += 1
        else:
            assert {"c", "d"} <= set(labels)
            assert all(len(set(pair) & set(labels)) == 1 for pair in ANTIPODAL_PAIRS)
    assert len(five_sets) == 56 and with_pair == 48

    print(json.dumps({
        "status": "exact_ordinary_algebra_passed",
        "lean_check": False,
        "point_model": "(t,1/t)",
        "parameters": {name: {"coefficient": str(c), "v_exponent": e}
                       for name, (c, e) in PARAMETERS.items()},
        "V_definition": "v^2 = (281 + 5*sqrt(2185))/234; v>0",
        "V_bounds": ["2", "9/4"],
        "irreducible_polynomial": [117, -281, 52],
        "discriminant": discriminant,
        "four_products_checked_not_one": len(four_sets),
        "four_product_cases_by_v_exponent": {e: product_cases.count(e) for e in (0, 1, 2)},
        "triangle_radius_squares_checked": len(radius_table),
        "common_radius_square": RADIUS_SQUARE.encode(),
        "full_links": full_links,
        "five_sets_checked": len(five_sets),
        "five_sets_with_antipodal_pair": with_pair,
        "five_sets_without_antipodal_pair": len(five_sets) - with_pair,
        "distinct_squared_radius_count_histogram": histogram,
        "rainbow_five_count": 0,
        "scope": "Eight points only; no claim for odd cardinality37 or the K61 budgets.",
    }, indent=2))


if __name__ == "__main__":
    main()
