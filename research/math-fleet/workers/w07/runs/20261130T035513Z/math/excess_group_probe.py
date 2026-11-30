#!/usr/bin/env python3
"""Exact bounded test of a new stable-excess grouping, not of the full target.

Predeclared scope: excess delta=0..12, stop after the first negative grouped
coefficient A(delta,k). No extension of this range after a passing run.
Only the standard library is used. All arithmetic is rational and exact.
"""

from collections import Counter
from fractions import Fraction
from math import factorial
from pathlib import Path
import json


def partitions(total, minimum=1):
    if total == 0:
        yield ()
        return
    for first in range(minimum, total + 1):
        for tail in partitions(total - first, first):
            yield (first,) + tail


def prime_divisors(value):
    result = []
    p = 2
    while p * p <= value:
        if value % p == 0:
            result.append(p)
            while value % p == 0:
                value //= p
        p += 1
    if value > 1:
        result.append(value)
    return result


def stable_term(excess_partition):
    parts = tuple(a + 1 for a in excess_partition)
    prime_counts = Counter(p for part in parts for p in prime_divisors(part))
    moment = Fraction(1)
    for p, count in prime_counts.items():
        moment *= Fraction(p + (1 - p) ** count, p + 1)
    denominator = 1
    for part, count in Counter(parts).items():
        denominator *= part ** count * factorial(count)
    return parts, moment, moment / denominator


def main():
    rows = []
    partition_count = 0
    first_negative = None
    excess_six = []
    for delta in range(13):
        groups = {}
        terms = []
        for excess_partition in partitions(delta):
            partition_count += 1
            parts, moment, coefficient = stable_term(excess_partition)
            k = len(parts)
            groups[k] = groups.get(k, Fraction(0)) + coefficient
            if delta == 6:
                excess_six.append({
                    "parts": parts,
                    "non_one_parts": k,
                    "moment": str(moment),
                    "coefficient": str(coefficient),
                })
            terms.append((parts, coefficient))
        rows.append({
            "delta": delta,
            "group_coefficients": {str(k): str(v) for k, v in sorted(groups.items())},
            "individual_negative_terms": sum(v < 0 for _, v in terms),
        })
        negatives = [(k, v) for k, v in groups.items() if v < 0]
        if negatives:
            first_negative = {
                "delta": delta,
                "groups": [{"k": k, "value": str(v)} for k, v in sorted(negatives)],
            }
            break
    expected_six = {
        "1": "1/56", "2": "79/1440", "3": "89/12960",
        "4": "5/288", "5": "1/4608", "6": "1/46080",
    }
    observed_six = next(row["group_coefficients"] for row in rows if row["delta"] == 6)
    assert observed_six == expected_six
    result = {
        "scope": "Stable-excess logarithmic moment groups A(delta,k), delta 0..12; finite evidence only",
        "predeclared_max_delta": 12,
        "stopping_rule": "Stop after the first negative grouped coefficient; do not expand the range",
        "partition_count": partition_count,
        "first_negative_group": first_negative,
        "excess_six_manual_formula_verified": True,
        "excess_six_terms": excess_six,
        "groups": rows,
    }
    destination = Path(__file__).with_suffix(".json")
    destination.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({
        "partition_count": partition_count,
        "first_negative_group": first_negative,
        "excess_six_manual_formula_verified": True,
        "output": str(destination),
    }))


if __name__ == "__main__":
    main()
