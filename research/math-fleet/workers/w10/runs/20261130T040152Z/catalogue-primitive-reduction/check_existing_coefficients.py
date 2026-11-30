"""Apply the proved primitive transform to existing exact coefficient data.

No new catalogue coefficient, degree range, modulus scan, or Lean result is
computed. The input is the immutable same-repository w03 certificate.
"""

from fractions import Fraction
import hashlib
import json
from math import prod
from pathlib import Path


EXPECTED_INPUT_SHA256 = "a9ed376a88c570ad263cc58859b5ac36074f6a6efc1b67801de3eb3f5fc97692"
EXPECTED_INPUT_GIT_BLOB = "b19d85024213bdd4189a8416df292bd6d7250ef4"


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def mobius(n):
    sign = 1
    p = 2
    while p * p <= n:
        if n % p == 0:
            n //= p
            sign = -sign
            if n % p == 0:
                return 0
        p += 1
    return -sign if n > 1 else sign


def prime_product_plus_one(n):
    return prod(p + 1 for p in range(2, n + 1)
                if all(p % d for d in range(2, p)))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    root = Path(__file__).resolve().parent
    source = root / "inputs" / "w03_certificates.json"
    raw = source.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == EXPECTED_INPUT_SHA256, "input SHA256")
    git_blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + bytes([0]) + raw).hexdigest()
    require(git_blob == EXPECTED_INPUT_GIT_BLOB, "input Git blob")
    saved = json.loads(raw)
    source_rows = saved["normalization_bridge"]["rows"]
    require([row["n"] for row in source_rows] == list(range(2, 15)), "exact input degree set")

    # Degree one is the normalized symmetric-series extension, not the
    # catalogue's exceptional unnormalized cyclotomic formula.
    e = {1: Fraction(0)}
    for row in source_rows:
        e[row["n"]] = Fraction(row["normalized_catalog_value"])
    a = {
        n: sum((Fraction(mobius(g), g) * e[n // g] for g in divisors(n)), Fraction(0))
        for n in e
    }
    Q = {n: prime_product_plus_one(n) for n in e}
    b = {n: n * Q[n] * e[n] for n in e}
    A = {n: n * Q[n] * a[n] for n in e}
    rows = []
    for n in sorted(e):
        inverse = sum((a[n // g] / g for g in divisors(n)), Fraction(0))
        require(inverse == e[n], f"rational inverse at {n}")
        require(b[n].denominator == A[n].denominator == 1, f"integer scaling at {n}")
        for g in divisors(n):
            require(Q[n] % Q[n // g] == 0, f"integer prime-product ratio at {n},{g}")
        forward_integer = sum(mobius(g) * (Q[n] // Q[n // g]) * b[n // g]
                              for g in divisors(n))
        inverse_integer = sum((Q[n] // Q[n // g]) * A[n // g] for g in divisors(n))
        require(forward_integer == A[n], f"integer forward at {n}")
        require(inverse_integer == b[n], f"integer inverse at {n}")
        rows.append({
            "n": n,
            "e_n": str(e[n]),
            "e_n_origin": "normalized_extension_definition" if n == 1 else "existing_source_certificate",
            "a_n_derived_by_mobius_inversion": str(a[n]),
            "Q_n": Q[n],
            "b_n": int(b[n]),
            "A_n": int(A[n]),
            "inverse_reconstruction_passed": True,
        })

    result = {
        "status": "exact_transform_of_existing_coefficients",
        "source_repository": "tharunekam/open-math-agents",
        "source_commit": "cc574d7f96c489e1baa4f93555c774268323b32c",
        "source_path": "research/math-fleet/workers/w03/runs/20261130T035409Z/nonnegativity/certificates.json",
        "source_sha256": EXPECTED_INPUT_SHA256,
        "source_git_blob": EXPECTED_INPUT_GIT_BLOB,
        "existing_source_degree_range": [2, 14],
        "degree_one": "defined as zero only in the normalized symmetric-series extension",
        "new_catalogue_coefficients_evaluated": 0,
        "new_degree_or_modulus_search": False,
        "independent_recomputation_of_source_coefficients": False,
        "kernel_checked": False,
        "all_a_positive_in_existing_source_range": all(a[n] > 0 for n in range(2, 15)),
        "primitive_positivity_status": "unproved_and_unrefuted_candidate",
        "rows": rows,
        "degree_14_example": {
            "all_even_ordinary_euler_parts": str(e[7] / 2),
            "all_parts_divisible_by_seven": str(e[2] / 7),
            "primitive_gcd_one": str(a[14]),
            "complete_coefficient_from_source": str(e[14]),
            "gcd_partition_identity": "61/288 = 227/2016 + 1/36 + 1/14",
            "logarithmic_partition_blocks_are_different": True,
        },
    }
    (root / "EXISTING_COEFFICIENT_TRANSFORM.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k not in ("rows", "degree_14_example")}))
    for row in rows:
        print(json.dumps(row))


if __name__ == "__main__":
    main()
