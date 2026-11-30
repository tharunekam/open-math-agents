"""Exact, bounded localization attempt at one previously certified modulus.

Compute T[n] = 2*M*[x^n] S_M for 0 <= n <= 2048.  Divisor polynomials are
streamed; only two degree-2048 series and the accumulator are retained.
This program never searches another modulus or raises the degree bound.
"""

from fractions import Fraction
from hashlib import sha256
from math import prod
from pathlib import Path
import json


PRIMES = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
M = prod(PRIMES)
DEGREE_BOUND = 2048


def divisors_with_masks():
    ds = [(1, 0, 1)]
    for i, p in enumerate(PRIMES):
        ds += [(d*p, mask | (1 << i), -mu) for d, mask, mu in ds]
    return sorted(ds)


def apply_euler_factor(coefficients, j, exponent):
    """Apply (1-x^j)^exponent modulo x^(DEGREE_BOUND+1)."""
    assert exponent in (-1, 1)
    if exponent == 1:
        for n in range(DEGREE_BOUND, j-1, -1):
            coefficients[n] -= coefficients[n-j]
    else:
        for n in range(j, DEGREE_BOUND+1):
            coefficients[n] += coefficients[n-j]


def main():
    assert M == 100280245065
    ds = divisors_with_masks()
    assert len(ds) == 1024 and ds[0][0] == 1 and ds[-1][0] == M
    short_divisors = [(j, mask, mu) for j, mask, mu in ds
                      if j <= DEGREE_BOUND]
    T = [0] * (DEGREE_BOUND+1)
    operation_factors = 0
    for d, mask, mu_d in ds:
        direct = [1] + [0] * DEGREE_BOUND
        inverse = [1] + [0] * DEGREE_BOUND
        for j, submask, mu_j in short_divisors:
            if submask & mask != submask:
                continue
            # M is squarefree, so mu(d/j) = mu(d)*mu(j) for j|d.
            exponent = mu_d * mu_j
            apply_euler_factor(direct, j, exponent)
            apply_euler_factor(inverse, j, -exponent)
            operation_factors += 1
        assert direct[0] == inverse[0] == 1
        assert direct[1] == -mu_d and inverse[1] == mu_d
        weight = M // d
        assert weight*d == M
        for n in range(DEGREE_BOUND+1):
            T[n] += weight*(direct[n]+inverse[n])

    assert T[0] == 2*sum(M//d for d, _, _ in ds)
    assert T[1] == 0
    negatives = [n for n in range(2, DEGREE_BOUND+1) if T[n] < 0]
    minimum_degree = min(range(2, DEGREE_BOUND+1), key=T.__getitem__)
    minimum = Fraction(T[minimum_degree], 2*M)
    result = {
        "purpose": "fixed-modulus localization within an explicit degree bound",
        "M": M, "prime_factors": list(PRIMES),
        "divisor_count": len(ds), "degree_bound": DEGREE_BOUND,
        "tested_degrees": {"lower": 2, "upper": DEGREE_BOUND},
        "coefficient_scaling": "T[n]=2*M*[x^n]S_M(x)",
        "method": "integer truncated Mobius Euler-factor multiplication; streaming divisors",
        "nontrivial_euler_factors_processed": operation_factors,
        "negative_degrees": negatives,
        "first_negative_degree": negatives[0] if negatives else None,
        "minimum_degree": minimum_degree,
        "minimum_scaled_integer": T[minimum_degree],
        "minimum_coefficient": {"numerator": minimum.numerator,
                                "denominator": minimum.denominator},
        "floating_point_used": False,
        "bound_extended": False,
        "other_moduli_examined": False,
        "lean_checked": False,
        "existing_existential_proof_modified": False,
        "source_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "scaled_integer_coefficients_0_through_bound": T,
    }
    if negatives:
        n = negatives[0]
        value = Fraction(T[n], 2*M)
        result["first_negative_coefficient"] = {
            "numerator": value.numerator, "denominator": value.denominator}
    out = Path(__file__).with_name("BOUNDED_RESULT.json")
    out.write_text(json.dumps(result, indent=2) + "\n")
    summary = {key: value for key, value in result.items()
               if key != "scaled_integer_coefficients_0_through_bound"}
    print(json.dumps(summary, indent=2))
    print("result_sha256", sha256(out.read_bytes()).hexdigest())


if __name__ == "__main__":
    main()
