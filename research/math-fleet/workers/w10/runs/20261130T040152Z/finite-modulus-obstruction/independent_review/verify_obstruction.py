#!/usr/bin/env python3
"""Independent rational certificate for a finite-modulus sign obstruction.

No floating-point arithmetic, third-party modules, network access, or author
certificate is used. Rational arctangent bounds enclose pi. Alternating sine
polynomials are bounded term by term using integer outward rounding at two
different rational endpoints. The product is compared by integer arithmetic.
"""
from fractions import Fraction
from hashlib import sha256
from math import factorial, gcd, prod
from pathlib import Path
import json

PRIMES = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
MODULUS = 100280245065
EXPONENT = 37327641992
PI_SCALE = 10 ** 42
FACTOR_SCALE = 10 ** 30
RESULT_SCALE = 10 ** 12


def ceil_div(a, b):
    assert a >= 0 and b > 0
    return (a + b - 1) // b


def atan_interval(q, terms):
    """An even number of alternating terms gives a lower endpoint."""
    assert q > 1 and terms > 0 and terms % 2 == 0
    total = sum((Fraction((-1) ** j, (2 * j + 1) * q ** (2 * j + 1))
                 for j in range(terms)), Fraction())
    next_term = Fraction(1, (2 * terms + 1) * q ** (2 * terms + 1))
    return total, total + next_term


def pi_interval():
    a_lo, a_hi = atan_interval(5, 32)
    b_lo, b_hi = atan_interval(239, 10)
    lo, hi = 16 * a_lo - 4 * b_hi, 16 * a_hi - 4 * b_lo
    pi_lo = lo.numerator * PI_SCALE // lo.denominator
    pi_hi = ceil_div(hi.numerator * PI_SCALE, hi.denominator)
    assert 3 * PI_SCALE < pi_lo < pi_hi < 4 * PI_SCALE
    assert Fraction(pi_lo, PI_SCALE) <= lo < hi <= Fraction(pi_hi, PI_SCALE)
    return pi_lo, pi_hi


def rounded_sine_polynomial(numerator, denominator, last_index, lower):
    """Bound sum_{j=0}^last_index (-1)^j x^(2j+1)/(2j+1)!.

    Return an integer in units FACTOR_SCALE. Every term is rounded separately
    in the direction needed for an enclosure of this polynomial.
    """
    assert numerator > 0 and denominator > 0
    result = 0
    for j in range(last_index + 1):
        power = 2 * j + 1
        a = numerator ** power * FACTOR_SCALE
        b = denominator ** power * factorial(power)
        floor_term = a // b
        ceil_term = ceil_div(a, b)
        if j % 2 == 0:
            result += floor_term if lower else ceil_term
        else:
            result -= ceil_term if lower else floor_term
    return result


def factor_interval(divisor, pi_lo, pi_hi):
    residue = EXPONENT % divisor
    reduced = min(residue, divisor - residue)
    assert 0 < 2 * reduced < divisor
    denominator = PI_SCALE * divisor
    numerator_lo, numerator_hi = pi_lo * reduced, pi_hi * reduced
    # Both rational endpoints lie strictly inside the increasing interval
    # (0, pi/2). In particular the upper endpoint is below pi_lo/2.
    assert 2 * reduced * pi_hi < divisor * pi_lo
    assert numerator_hi < 2 * denominator
    # The odd last index17 is a lower alternating partial sum, and the even
    # last index16 an upper sum; all terms decrease because 0<x<2.
    sine_lo = rounded_sine_polynomial(numerator_lo, denominator, 17, True)
    sine_hi = rounded_sine_polynomial(numerator_hi, denominator, 16, False)
    factor_lo, factor_hi = 2 * sine_lo, 2 * sine_hi
    assert 0 < factor_lo <= factor_hi <= 2 * FACTOR_SCALE + 100
    return reduced, factor_lo, factor_hi


def integer_identity(value):
    raw = value.to_bytes((value.bit_length() + 7) // 8, "big")
    return {"bits": value.bit_length(), "unsigned_big_endian_sha256": sha256(raw).hexdigest()}


def certify():
    assert prod(PRIMES) == MODULUS
    assert gcd(EXPONENT, MODULUS) == 1
    # Each listed factor is prime, verified by exhaustive trial division.
    for prime in PRIMES:
        assert prime > 1 and all(prime % d for d in range(2, prime))
    pi_lo, pi_hi = pi_interval()
    rows = []
    pos_lo = pos_hi = neg_lo = neg_hi = 1
    positive_count = negative_count = 0
    for mask in range(1, 1 << len(PRIMES)):
        chosen = [p for i, p in enumerate(PRIMES) if mask & (1 << i)]
        divisor = prod(chosen)
        mobius = (-1) ** len(chosen)
        reduced, lo, hi = factor_interval(divisor, pi_lo, pi_hi)
        rows.append({"divisor": divisor, "moebius": mobius,
                     "reduced_residue": reduced, "factor_lower_numerator": lo,
                     "factor_upper_numerator": hi})
        if mobius == 1:
            positive_count += 1
            pos_lo *= lo
            pos_hi *= hi
        else:
            negative_count += 1
            neg_lo *= lo
            neg_hi *= hi
    assert positive_count == 511 and negative_count == 512
    assert len(rows) == len({r["divisor"] for r in rows}) == 1023
    # There is one more reciprocal factor than direct factors, hence one
    # factor of FACTOR_SCALE remains in each product numerator.
    lower_num = MODULUS ** 2 * FACTOR_SCALE * pos_lo
    lower_den = neg_hi
    upper_num = MODULUS ** 2 * FACTOR_SCALE * pos_hi
    upper_den = neg_lo
    assert lower_num * upper_den <= upper_num * lower_den
    lower_endpoint = lower_num * RESULT_SCALE // lower_den
    upper_endpoint = ceil_div(upper_num * RESULT_SCALE, upper_den)
    assert lower_endpoint * lower_den <= lower_num * RESULT_SCALE
    assert upper_num * RESULT_SCALE <= upper_endpoint * upper_den
    assert 40 * lower_num > lower_den
    assert 30 * upper_num < upper_den
    assert upper_num < upper_den
    return {
        "schema_version": 1,
        "method": "Independent integer outward rounding of alternating sine polynomials at rational endpoints; no floating point.",
        "modulus": MODULUS, "primes": list(PRIMES), "exponent": EXPONENT,
        "gcd": gcd(EXPONENT, MODULUS),
        "pi": {"formula": "16*atan(1/5)-4*atan(1/239)", "atan_terms": [32, 10],
               "lower_numerator": pi_lo, "upper_numerator": pi_hi,
               "denominator": PI_SCALE},
        "factor_denominator": FACTOR_SCALE,
        "sine_lower_last_index": 17, "sine_upper_last_index": 16,
        "positive_moebius_factors": positive_count,
        "negative_moebius_factors": negative_count,
        "factors": sorted(rows, key=lambda r: r["divisor"]),
        "product": {
            "expression": "M*abs(C_M'(exp(2*pi*i*k/M)))",
            "formula": "M^2 * product_{e|M,e>1} (2*abs(sin(pi*k/e)))^mu(e)",
            "lower_endpoint_numerator": lower_endpoint,
            "upper_endpoint_numerator": upper_endpoint,
            "endpoint_denominator": RESULT_SCALE,
            "strictly_greater_than_1_over_40": True,
            "strictly_less_than_1_over_30": True,
            "strictly_less_than_one": True,
            "exact_lower_product_numerator": integer_identity(lower_num),
            "exact_lower_product_denominator": integer_identity(lower_den),
            "exact_upper_product_numerator": integer_identity(upper_num),
            "exact_upper_product_denominator": integer_identity(upper_den),
        },
        "scope": "Ordinary exact arithmetic certificate for an arbitrary finite modulus. Not Lean checked, no explicit negative coefficient index, no A086811 catalogue counterexample or novelty claim.",
    }


if __name__ == "__main__":
    out = Path(__file__).with_name("INDEPENDENT_CERTIFICATE.json")
    result = certify()
    out.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"certificate": out.name, "bytes": out.stat().st_size,
                      "sha256": sha256(out.read_bytes()).hexdigest(),
                      "modulus": result["modulus"], "factor_count": len(result["factors"]),
                      "product_bounds": [result["product"]["lower_endpoint_numerator"],
                                         result["product"]["upper_endpoint_numerator"],
                                         result["product"]["endpoint_denominator"]],
                      "strict_upper_bound": "1/30"}))
