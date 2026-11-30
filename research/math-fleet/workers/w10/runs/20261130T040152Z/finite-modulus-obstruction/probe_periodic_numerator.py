"""Targeted exact finite-period test of weighted cyclotomic reciprocal sums.

No range over moduli is searched. Supply one explicit modulus. The output
also checks the exact 2-adic transfer to 4*M when M is odd.
"""

from fractions import Fraction
from hashlib import sha256
import argparse
import json
from pathlib import Path


def factor(n):
    result = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            result[p] = result.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        result[n] = 1
    return result


def divisors(n):
    result = [1]
    for p, exponent in factor(n).items():
        result = [d * p**a for d in result for a in range(exponent + 1)]
    return sorted(result)


def mobius(n):
    f = factor(n)
    return 0 if any(a > 1 for a in f.values()) else (-1) ** len(f)


def euler_product(exponents, length):
    coefficients = [1] + [0] * (length - 1)
    for j, exponent in exponents:
        if exponent == 1:
            for k in range(length - 1, j - 1, -1):
                coefficients[k] -= coefficients[k - j]
        elif exponent == -1:
            for k in range(j, length):
                coefficients[k] += coefficients[k - j]
        else:
            assert exponent == 0
    return coefficients


def normalized_cyclotomic(d):
    result = euler_product([(j, mobius(d // j)) for j in divisors(d)], d + 1)
    degree = 1 if d == 1 else d
    if d > 1:
        for p in factor(d):
            degree = degree // p * (p - 1)
    assert all(c == 0 for c in result[degree + 1:])
    assert abs(result[degree]) == 1
    return result[:degree + 1]


def inverse_numerator(d):
    # Q_d=(1-x**d)/C_d; the j=d Euler factor cancels exactly.
    if d == 1:
        return [1]
    result = euler_product([(j, -mobius(d // j)) for j in divisors(d) if j != d], d)
    phi = d
    for p in factor(d):
        phi = phi // p * (p - 1)
    assert all(c == 0 for c in result[d - phi + 1:])
    return result


def fraction_record(x):
    return {"numerator": x.numerator, "denominator": x.denominator}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("M", type=int)
    args = parser.parse_args()
    M = args.M
    assert M > 1
    ds = divisors(M)
    reciprocal = [0] * M
    polynomial = [0] * M
    for d in ds:
        weight = M // d
        Q = inverse_numerator(d)
        assert len(Q) == d
        for k in range(M):
            reciprocal[k] += weight * Q[k % d]
        C = normalized_cyclotomic(d)
        for k, coefficient in enumerate(C):
            assert k < M
            polynomial[k] += weight * coefficient

    assert sum(reciprocal) == M * M
    assert reciprocal[1] + polynomial[1] == 0
    first_inverse_negative = next((k for k, c in enumerate(reciprocal) if c < 0), None)
    first_full_negative = next((k for k in range(2, M)
                                if reciprocal[k] + polynomial[k] < 0), None)
    minimum = min(range(M), key=reciprocal.__getitem__)
    result = {
        "purpose": "single-modulus exact periodic numerator and 2-adic obstruction test",
        "M": M,
        "factorization": factor(M),
        "divisor_count": len(ds),
        "reciprocal_coefficients_scaled_by_M": True,
        "reciprocal_period": M,
        "reciprocal_period_sum_scaled": sum(reciprocal),
        "minimum_reciprocal_residue": minimum,
        "minimum_reciprocal_value": fraction_record(Fraction(reciprocal[minimum], M)),
        "first_negative_reciprocal_residue": first_inverse_negative,
        "first_negative_full_coefficient_below_M": first_full_negative,
        "script_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "floating_point_used": False,
        "universal_positivity_claim": False,
        "lean_checked": False,
    }
    if first_inverse_negative is not None:
        k = first_inverse_negative
        result["counterexample"] = {"M": M, "n": M + k,
                                      "coefficient": fraction_record(Fraction(reciprocal[k], 2*M))}
    elif first_full_negative is not None:
        k = first_full_negative
        result["counterexample"] = {"M": M, "n": k,
                                      "coefficient": fraction_record(Fraction(reciprocal[k]+polynomial[k], 2*M))}
    if M % 2 == 1:
        def F(k):
            return reciprocal[k % M] + (polynomial[k] if k < M else 0)
        candidate = min(range(2, 8*M, 4), key=lambda k: 6*F(k)-F(k//2))
        value = Fraction(6*F(candidate)-F(candidate//2), 8*M)
        result["four_M_transfer"] = {
            "M": 4*M, "minimum_degree_examined": candidate,
            "coefficient": fraction_record(value),
            "range_reason": "all potentially negative n=2 mod4 below4M, plus one complete later period",
            "negative": value < 0,
        }
        if value < 0:
            result["counterexample"] = {"M": 4*M, "n": candidate,
                                         "coefficient": fraction_record(value)}
    out = Path(__file__).with_name(f"PERIODIC_{M}.json")
    out.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
