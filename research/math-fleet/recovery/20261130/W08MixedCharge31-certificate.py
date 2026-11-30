#!/usr/bin/env python3
"""Exact rational replay for the ordinary mixed-five charge bound.

Default verification uses only Python's standard library.  The optional
--regenerate mode uses SciPy solely to discover dual candidates; every
candidate is then checked by Fraction arithmetic before any file is written.
This is not a Lean proof or a repository catalogue checker.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import platform
import sys

CAP = 8350
HIGH = tuple(range(21, 29))
LOW = tuple(range(1, 21))
PARAMETERS = {
    "charge_coefficient": 31,
    "total_u_cap": CAP,
    "high_weights": list(HIGH),
    "low_weights": list(LOW),
    "high_count_max": 36,
    "effective_low_count_bound": "103-h",
}
HERE = Path(__file__).resolve()
DEFAULT_CERTIFICATE = HERE.with_name("W08MixedCharge31-certificate.json")


def u(w: int) -> Fraction:
    return Fraction(w * (w + 1), 2)


def high_gap(w: int) -> Fraction:
    return Fraction(w * (-2 * w * w + 87 * w - 26), 8)


def low_gap(w: int) -> Fraction:
    return Fraction(w * (-w * w + 20 * w + 1), 2)


def min_high_cost(h: int, weight: int) -> Fraction:
    """Discrete convex lower envelope of sum u(w) at fixed count and sum."""
    a, r = divmod(weight, h)
    return (h - r) * u(a) + r * u(a + 1)


def domains():
    for h in range(1, 37):
        for weight in range(21 * h, 28 * h + 1):
            if min_high_cost(h, weight) <= CAP:
                yield h, weight


def rational(value) -> Fraction:
    if not isinstance(value, str):
        raise ValueError("Dual entries must be exact rational strings.")
    q = Fraction(value)
    if str(q) != value:
        raise ValueError("Dual entries must have canonical Fraction spelling.")
    return q


def check_row(row):
    if not isinstance(row, list) or len(row) != 6:
        raise ValueError("A case must be [h,W,lambda,mu,alpha,beta].")
    h, weight = row[:2]
    if type(h) is not int or type(weight) is not int:
        raise ValueError("The discrete case indices must be integers.")
    lam, mu, alpha, beta = map(rational, row[2:])
    if lam < 0 or mu < 0:
        raise ValueError(f"Negative inequality multiplier in {(h, weight)}.")
    for w in HIGH:
        gain = -Fraction(w * w, 8) - high_gap(w)
        if lam * u(w) + alpha + beta * w < gain:
            raise ValueError(f"Invalid high dual inequality at {(h, weight, w)}.")
    for w in LOW:
        gain = Fraction(weight * w, 8) - low_gap(w)
        if lam * u(w) + mu < gain:
            raise ValueError(f"Invalid low dual inequality at {(h, weight, w)}.")
    bound = (
        Fraction(weight * weight, 8)
        + lam * CAP
        + mu * (103 - h)
        + alpha * h
        + beta * weight
    )
    if bound >= 0:
        raise ValueError(f"Nonnegative certified bound {bound} at {(h, weight)}.")
    return bound


def verify(certificate, *, bind_script=True):
    if not isinstance(certificate, dict) or set(certificate) != {
        "format", "parameters", "checkpoint", "generator",
        "generator_sha256", "cases"
    }:
        raise ValueError("Unexpected certificate schema.")
    if certificate["format"] != "W08MixedCharge31-rational-duals-v1":
        raise ValueError("Unexpected certificate format.")
    if certificate["parameters"] != PARAMETERS:
        raise ValueError("The hard-coded mathematical parameters were changed.")
    if certificate["checkpoint"] != "7ba7373fb51429b6450b14efb39fb033a3b1db9c":
        raise ValueError("Unexpected source checkpoint.")
    if bind_script and certificate["generator_sha256"] != hashlib.sha256(
        HERE.read_bytes()
    ).hexdigest():
        raise ValueError("Certificate is not bound to these exact script bytes.")
    if not isinstance(certificate["cases"], list):
        raise ValueError("Cases must be a list.")

    # These checks justify the finite domain and the discarded low-degree case.
    assert 36 * u(21) <= CAP < 37 * u(21)
    assert all(low_gap(w) >= 0 for w in LOW)
    for a in range(21, 29):
        for w in HIGH:
            assert u(w) >= u(a) + (a + 1) * (w - a)

    expected = set(domains())
    seen = set()
    worst = None
    for row in certificate["cases"]:
        h, weight = row[:2]
        key = (h, weight)
        if key not in expected or key in seen:
            raise ValueError(f"Unexpected or duplicate case {key}.")
        seen.add(key)
        bound = check_row(row)
        if worst is None or bound > worst[0]:
            worst = bound, key
    if seen != expected:
        raise ValueError(f"Missing {len(expected - seen)} admissible cases.")
    return {
        "status": "PASS_EXACT_RATIONAL_REPLAY",
        "case_count": len(seen),
        "dual_inequalities_checked": len(seen) * (len(HIGH) + len(LOW)),
        "worst_upper_bound": str(worst[0]),
        "worst_case": list(worst[1]),
        "scope": "ordinary finite dual certificate; not Lean or catalogue acceptance",
    }


def regenerate(path: Path):
    # Solver output is never trusted directly: check_row and verify are exact.
    import os
    os.environ["OPENBLAS_NUM_THREADS"] = "1"
    os.environ["OMP_NUM_THREADS"] = "1"
    import numpy as np
    import scipy
    from scipy.optimize import linprog

    equality_rows = [
        [1] * len(HIGH) + [0] * len(LOW),
        list(HIGH) + [0] * len(LOW),
    ]
    inequality_rows = [
        [float(u(w)) for w in HIGH + LOW],
        [0] * len(HIGH) + [1] * len(LOW),
    ]
    cases = []
    for h, weight in domains():
        gains = (
            [-Fraction(w * w, 8) - high_gap(w) for w in HIGH]
            + [Fraction(weight * w, 8) - low_gap(w) for w in LOW]
        )
        result = linprog(
            [-float(v) for v in gains],
            A_ub=inequality_rows,
            b_ub=[CAP, 103 - h],
            A_eq=equality_rows,
            b_eq=[h, weight],
            bounds=(0, None),
            method="highs",
        )
        if not result.success:
            raise RuntimeError(f"Discovery failed for {(h, weight)}: {result.message}")
        dual = [
            Fraction(float(-v)).limit_denominator(1_000_000)
            for v in (
                list(result.ineqlin.marginals)
                + list(result.eqlin.marginals)
            )
        ]
        row = [h, weight] + [str(v) for v in dual]
        check_row(row)
        cases.append(row)
    certificate = {
        "format": "W08MixedCharge31-rational-duals-v1",
        "parameters": PARAMETERS,
        "checkpoint": "7ba7373fb51429b6450b14efb39fb033a3b1db9c",
        "generator": {
            "python": platform.python_version(),
            "numpy": np.__version__,
            "scipy": scipy.__version__,
            "solver": "scipy.optimize.linprog(method='highs'); discovery only",
        },
        "generator_sha256": hashlib.sha256(HERE.read_bytes()).hexdigest(),
        "cases": cases,
    }
    report = verify(certificate)
    path.write_text(json.dumps(certificate, indent=2) + "\n", encoding="utf-8")
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--regenerate", action="store_true")
    parser.add_argument("--certificate", type=Path, default=DEFAULT_CERTIFICATE)
    args = parser.parse_args()
    if args.regenerate:
        report = regenerate(args.certificate)
    else:
        report = verify(json.loads(args.certificate.read_text(encoding="utf-8")))
    report["certificate_sha256"] = hashlib.sha256(
        args.certificate.read_bytes()
    ).hexdigest()
    report["script_sha256"] = hashlib.sha256(HERE.read_bytes()).hexdigest()
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
