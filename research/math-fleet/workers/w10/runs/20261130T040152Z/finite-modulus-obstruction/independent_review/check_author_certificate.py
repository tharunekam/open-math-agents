#!/usr/bin/env python3
"""Independently enclose every author factor, without running author code.

Uses the reviewer's own endpoint/Taylor implementation at higher precision.
The resulting narrower intervals must lie inside the author's saved dyadic
intervals. Recomputes the author's exact product and recorded integer hashes.
"""
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import argparse
import json
import verify_obstruction as core


def main(author_directory=None):
    directory = Path(__file__).resolve().parent
    author = (Path(author_directory) if author_directory is not None else
              directory.parent / "a086811_finite_modulus_research")
    data_path = author / "FOURIER_CERTIFICATE.json"
    source_path = author / "certify_fourier_obstruction.py"
    data = json.loads(data_path.read_text())
    assert data["source_sha256"] == sha256(source_path.read_bytes()).hexdigest()
    assert data["M"] == core.MODULUS and data["primitive_root_numerator"] == core.EXPONENT
    assert data["prime_factors"] == list(core.PRIMES) and data["primitive_root_gcd"] == 1
    assert data["dyadic_precision_bits"] == 192
    author_scale = 1 << 192
    pi_scale, factor_scale = 10 ** 70, 10 ** 66
    a_lo, a_hi = core.atan_interval(5, 52)
    b_lo, b_hi = core.atan_interval(239, 16)
    pi_lo, pi_hi = 16 * a_lo - 4 * b_hi, 16 * a_hi - 4 * b_lo
    pi_l = pi_lo.numerator * pi_scale // pi_lo.denominator
    pi_u = core.ceil_div(pi_hi.numerator * pi_scale, pi_hi.denominator)
    assert Fraction(pi_l, pi_scale) <= pi_lo < pi_hi <= Fraction(pi_u, pi_scale)
    assert int(data["pi_lower_scaled"]) * pi_scale <= pi_l * author_scale
    assert pi_u * author_scale <= int(data["pi_upper_scaled"]) * pi_scale
    core.FACTOR_SCALE = factor_scale
    reference = json.loads((directory / "INDEPENDENT_CERTIFICATE.json").read_text())
    expected = {r["divisor"]: r for r in reference["factors"]}
    rows = data["sine_factor_intervals"]
    assert len(rows) == len(expected) == 1023
    assert len({r["m"] for r in rows}) == len(rows)
    pos_l = pos_u = neg_l = neg_u = 1
    passed = []
    for row in rows:
        m, mu, reduced = row["m"], row["mobius"], row["reduced_numerator"]
        old = expected[m]
        assert mu == old["moebius"] and reduced == old["reduced_residue"]
        assert 0 < 2 * reduced < m
        assert 2 * reduced * pi_u < m * pi_l
        den = pi_scale * m
        # Independent narrower enclosure by monotone endpoint evaluation.
        lower = 2 * core.rounded_sine_polynomial(pi_l * reduced, den, 31, True)
        upper = 2 * core.rounded_sine_polynomial(pi_u * reduced, den, 30, False)
        saved_lower = int(row["twice_sine_lower_scaled"])
        saved_upper = int(row["twice_sine_upper_scaled"])
        assert 0 < saved_lower <= saved_upper
        assert saved_lower * factor_scale <= lower * author_scale, m
        assert upper * author_scale <= saved_upper * factor_scale, m
        passed.append(m)
        if mu == 1:
            pos_l *= saved_lower
            pos_u *= saved_upper
        else:
            assert mu == -1
            neg_l *= saved_lower
            neg_u *= saved_upper
    lower_num = core.MODULUS ** 2 * author_scale * pos_l
    lower_den = neg_u
    upper_num = core.MODULUS ** 2 * author_scale * pos_u
    upper_den = neg_l
    products = {"lower_numerator": lower_num, "lower_denominator": lower_den,
                "upper_numerator": upper_num, "upper_denominator": upper_den}
    for label, integer in products.items():
        assert core.integer_identity(integer)["unsigned_big_endian_sha256"] == \
            data["large_integer_product_digests"][label + "_sha256"]
    assert 40 * lower_num > lower_den
    assert 30 * upper_num < upper_den
    short = data["rational_enclosure"]
    assert short["lower_numerator"] == lower_num * short["denominator"] // lower_den
    assert short["upper_numerator"] == core.ceil_div(upper_num * short["denominator"], upper_den)
    assert short == {"lower_numerator": 26672938146,
                     "upper_numerator": 26672938147, "denominator": 10 ** 12}
    result = {
        "status": "all_saved_author_intervals_independently_verified",
        "author_source_sha256": sha256(source_path.read_bytes()).hexdigest(),
        "author_certificate_sha256": sha256(data_path.read_bytes()).hexdigest(),
        "author_code_executed": False,
        "reviewer_method": "Rational monotone endpoint evaluation, 52/16 arctangent terms, lower sine index31 and upper30, termwise decimal integer outward rounding.",
        "pi_denominator": pi_scale, "sine_denominator": factor_scale,
        "independently_enclosed_pi_inside_author_interval": True,
        "factor_intervals_verified": len(passed),
        "factor_divisors": sorted(passed),
        "narrower_reviewer_intervals_inside_every_author_interval": True,
        "saved_product_digests_match": True,
        "strict_product_bounds": {"lower": "1/40", "upper": "1/30"},
        "rational_enclosure": short,
        "scope": "Checks the exact saved source/data identities and all 1023 interval/product claims. The mathematical implication is reviewed separately in INDEPENDENT_REVIEW.md.",
    }
    out = directory / "AUTHOR_CERTIFICATE_CHECK.json"
    out.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": result["status"], "factor_intervals_verified": len(passed),
                      "author_code_executed": False, "bytes": out.stat().st_size,
                      "sha256": sha256(out.read_bytes()).hexdigest()}))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--author-directory", type=Path,
                        help="Directory containing the exact reviewed author source and JSON.")
    main(parser.parse_args().author_directory)
