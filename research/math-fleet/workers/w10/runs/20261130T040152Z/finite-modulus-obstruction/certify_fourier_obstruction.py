"""Exact certificate for one finite-modulus Fourier obstruction.

All decisions below use integers or fractions.  No floating point, third-party
library, source download, or exhaustive coefficient scan is used.  The
certificate bounds D * abs(C_D'(exp(2*pi*i*K/D))) below 1.

Pi is enclosed by Machin's identity and alternating arctangent series.  Sines
are enclosed by alternating Taylor sums plus the elementary Lipschitz bound.
The final product comparison is an exact integer inequality.
"""

from fractions import Fraction
from hashlib import sha256
from math import factorial, gcd, isqrt, prod
from pathlib import Path
import json


PRIMES = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
D = prod(PRIMES)
K = 37327641992
BITS = 192
SCALE = 1 << BITS


def ceil_div(a, b):
    assert b > 0
    return -((-a) // b)


def arctan_reciprocal_bounds(q, terms=80):
    """Even truncation is a lower bound; adding next term is an upper bound."""
    assert q > 1 and terms > 0 and terms % 2 == 0
    lower = sum((Fraction((-1) ** j, (2*j + 1) * q ** (2*j + 1))
                 for j in range(terms)), Fraction())
    upper = lower + Fraction(1, (2*terms + 1) * q ** (2*terms + 1))
    return lower, upper


def pi_bounds():
    a_lo, a_hi = arctan_reciprocal_bounds(5)
    b_lo, b_hi = arctan_reciprocal_bounds(239)
    lower = 16*a_lo - 4*b_hi
    upper = 16*a_hi - 4*b_lo
    scaled_lower = (lower.numerator * SCALE) // lower.denominator
    scaled_upper = ceil_div(upper.numerator * SCALE, upper.denominator)
    assert 3*SCALE < scaled_lower < scaled_upper < 4*SCALE
    return scaled_lower, scaled_upper


def sine_at_dyadic_bounds(x, terms=40):
    """Return integer L,U with L/SCALE <= sin(x/SCALE) <= U/SCALE.

    The even-length partial sum is a lower bound, and adding the next
    (positive) term is an upper bound.  At x/SCALE < 2 the term magnitudes
    decrease from the first term, as required by the alternating-series test.
    Individual rational terms are rounded in the safe direction before sum.
    """
    assert 0 <= x < 2*SCALE and terms % 2 == 0
    lower = upper = 0
    for j in range(terms):
        numerator = x ** (2*j + 1)
        denominator = SCALE ** (2*j) * factorial(2*j + 1)
        term_lo = numerator // denominator
        term_hi = ceil_div(numerator, denominator)
        if j % 2 == 0:
            lower += term_lo
            upper += term_hi
        else:
            lower -= term_hi
            upper -= term_lo
    j = terms
    upper += ceil_div(x ** (2*j + 1),
                      SCALE ** (2*j) * factorial(2*j + 1))
    return lower, upper


def twice_sine_bounds(r, m, pi_lo, pi_hi):
    assert 0 < 2*r < m
    angle_lo = (pi_lo * r) // m
    angle_hi = ceil_div(pi_hi * r, m)
    lo, hi = sine_at_dyadic_bounds(angle_lo)
    # |sin(a)-sin(b)| <= |a-b|; no endpoint monotonicity assumption is needed.
    uncertainty = angle_hi - angle_lo
    lo = 2*(lo - uncertainty)
    hi = 2*(hi + uncertainty)
    assert 0 < lo <= hi <= 2*SCALE + 1000
    return lo, hi


def squarefree_divisors_with_mobius():
    ds = [(1, 1)]
    for p in PRIMES:
        assert all(p % a for a in range(2, isqrt(p) + 1))
        ds += [(m*p, -mu) for m, mu in ds]
    return sorted(ds)


def integer_digest(value):
    return sha256(value.to_bytes((value.bit_length()+7)//8, "big")).hexdigest()


def main():
    assert D == 100280245065 and gcd(K, D) == 1
    pi_lo, pi_hi = pi_bounds()
    factors = []
    positive_lo = positive_hi = negative_lo = negative_hi = 1
    positive_count = negative_count = 0
    for m, mu in squarefree_divisors_with_mobius():
        if m == 1:
            continue
        residue = K % m
        r = min(residue, m-residue)
        lo, hi = twice_sine_bounds(r, m, pi_lo, pi_hi)
        factors.append({"m": m, "mobius": mu, "reduced_numerator": r,
                        "twice_sine_lower_scaled": str(lo),
                        "twice_sine_upper_scaled": str(hi)})
        if mu == 1:
            positive_count += 1
            positive_lo *= lo
            positive_hi *= hi
        else:
            assert mu == -1
            negative_count += 1
            negative_lo *= lo
            negative_hi *= hi
    assert positive_count == 511 and negative_count == 512
    # One more denominator factor gives one surviving SCALE in the numerator.
    lower_num = D*D*SCALE*positive_lo
    lower_den = negative_hi
    upper_num = D*D*SCALE*positive_hi
    upper_den = negative_lo
    assert 40*lower_num > lower_den
    assert 30*upper_num < upper_den
    denominator = 10**12
    short_lo = (denominator*lower_num) // lower_den
    short_hi = ceil_div(denominator*upper_num, upper_den)
    assert short_hi < denominator
    output = {
        "purpose": "exact Fourier obstruction to universal finite-modulus coefficient positivity",
        "M": D, "primitive_root_numerator": K, "prime_factors": list(PRIMES),
        "primitive_root_gcd": gcd(K, D), "dyadic_precision_bits": BITS,
        "pi_lower_scaled": str(pi_lo), "pi_upper_scaled": str(pi_hi),
        "arctan_terms": 80, "sine_lower_partial_sum_terms": 40,
        "positive_mobius_factor_count": positive_count,
        "negative_mobius_factor_count": negative_count,
        "bounded_quantity": "M * abs(C_M'(exp(2*pi*i*K/M)))",
        "strict_coarse_enclosure": {"lower": "1/40", "upper": "1/30"},
        "rational_enclosure": {"lower_numerator": short_lo,
                               "upper_numerator": short_hi,
                               "denominator": denominator},
        "integer_inequalities": {
            "40_times_lower_numerator_gt_lower_denominator": True,
            "30_times_upper_numerator_lt_upper_denominator": True,
            "upper_numerator_lt_upper_denominator": upper_num < upper_den},
        "large_integer_product_digests": {
            "lower_numerator_sha256": integer_digest(lower_num),
            "lower_denominator_sha256": integer_digest(lower_den),
            "upper_numerator_sha256": integer_digest(upper_num),
            "upper_denominator_sha256": integer_digest(upper_den)},
        "floating_point_used_for_certificate": False,
        "lean_checked": False,
        "specific_negative_coefficient_index_computed": False,
        "consequence": "There exists n with M <= n < 2*M and [x^n] S_M(x) < 0.",
        "does_not_refute_catalogue_specialization": True,
        "source_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "sine_factor_intervals": factors,
    }
    out = Path(__file__).with_name("FOURIER_CERTIFICATE.json")
    out.write_text(json.dumps(output, indent=2) + "\n")
    print(json.dumps({key: value for key, value in output.items()
                      if key != "sine_factor_intervals"}, indent=2))
    print("certificate_bytes", out.stat().st_size)
    print("certificate_sha256", sha256(out.read_bytes()).hexdigest())


if __name__ == "__main__":
    main()
