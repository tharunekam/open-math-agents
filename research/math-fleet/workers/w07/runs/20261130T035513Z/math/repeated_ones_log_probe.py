#!/usr/bin/env python3
"""Preserve an exact finite-prime obstruction discovered in inline calculations.

The structural degrees 3,9,15 were checked first, then 21. This script records
that counterexample and independently verifies it using the closed rational
logarithmic derivative. It does not test the original all-prime sign conjecture.
"""
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import json
import sympy as sp


def main():
    degree = 21
    inverse_phi6_period = [1, 1, 0, -1, -1, 0]
    a = [Fraction(1), Fraction(1), Fraction(2, 3)] + [
        Fraction(1, 2) + Fraction(inverse_phi6_period[n % 6], 12)
        for n in range(3, degree + 1)]
    h = [Fraction(0)] * (degree + 1)
    for n in range(1, degree + 1):
        h[n] = n * a[n] - sum(h[j] * a[n-j] for j in range(1, n))
    x = sp.Symbol('x')
    numerator = 12 - 12*x + 8*x**2 + x**3 - x**4 - 2*x**5
    rational = numerator / (12 * (1-x) * (1-x+x**2))
    log_derivative = sp.cancel(x * sp.diff(rational, x) / rational)
    # Independently obtain one coefficient by exact rational division.
    num, den = map(sp.Poly, sp.fraction(log_derivative), (x, x))
    denominator_coeffs = [den.nth(i) for i in range(den.degree() + 1)]
    quotient = []
    for n in range(degree + 1):
        val = num.nth(n) - sum(denominator_coeffs[j] * quotient[n-j]
                              for j in range(1, min(n, den.degree()) + 1))
        quotient.append(sp.cancel(val / denominator_coeffs[0]))
    exact = Fraction(int(sp.numer(quotient[degree])), int(sp.denom(quotient[degree])))
    assert exact == h[degree] == Fraction(-321589, 3981312)
    result = {
        "prime_set": [2, 3], "degree": degree,
        "A_degree_coefficient": str(a[degree]),
        "mean_log_derivative_coefficient": "1/4",
        "log_of_mean_derivative_coefficient": str(h[degree]),
        "coefficient_recurrence_equals_rational_derivative": True,
        "structural_degrees": {str(n): str(h[n]) for n in [3, 9, 15, 21]},
        "source_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "status": "finite-prime logarithmic-derivative positivity is false",
        "limitation": "Does not refute positivity of A, the full-prime mixture, or the original target.",
    }
    Path(__file__).with_suffix('.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
