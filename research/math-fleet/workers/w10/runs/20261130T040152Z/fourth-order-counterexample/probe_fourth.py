"""Exact fourth-order-only probe; does not construct primorials or target proofs.

The universal local moment formula is evaluated on positive four-part partitions.
This is bounded arithmetic evidence, not a positivity proof.
"""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
import argparse
import json
from math import factorial, prod
from pathlib import Path
import time


def factor_table(bound):
    values = [{} for _ in range(bound + 1)]
    for p in range(2, bound + 1):
        if values[p]:
            continue
        for k in range(p, bound + 1, p):
            t, a = k, 0
            while t % p == 0:
                t //= p
                a += 1
            values[k][p] = a
    return values


@lru_cache(None)
def local_numerator(p, minimum, count):
    return p + (p - 1) ** 4 * sum(
        p ** (3 * i) for i in range(minimum)
    ) + (-1) ** count * (p - 1) ** (4 - count) * p ** (3 * minimum)


def moment_ratio(parts, factors):
    fs = [factors[k] for k in parts]
    numerator = denominator = 1
    for p in set().union(*fs):
        vals = [f.get(p, 0) for f in fs]
        a = min(vals)
        numerator *= local_numerator(p, a, vals.count(a))
        denominator *= p + 1
    return numerator, denominator


def partitions4(n):
    for a in range(1, n // 4 + 1):
        for b in range(a, (n - a) // 3 + 1):
            for c in range(b, (n - a - b) // 2 + 1):
                yield a, b, c, n - a - b - c


def contribution(parts, factors):
    numerator, denominator = moment_ratio(parts, factors)
    denominator *= prod(parts)
    denominator *= prod(factorial(m) for m in Counter(parts).values())
    return Fraction(numerator, denominator)


def pair_kernel(k, ell, factors):
    result = Fraction()
    for a in range(1, k):
        for b in range(1, ell):
            parts = (a, k - a, b, ell - b)
            numerator, denominator = moment_ratio(parts, factors)
            result += Fraction(numerator, denominator * prod(parts))
    return result


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def mobius(n, factors):
    fs = factors[n]
    return 0 if any(a > 1 for a in fs.values()) else (-1) ** len(fs)


def rational_record(value):
    return {"numerator": value.numerator, "denominator": value.denominator}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--bound", type=int, default=128)
    parser.add_argument("--output", default="FOURTH_PROBE.json")
    args = parser.parse_args()
    bound = args.bound
    factors = factor_table(bound)
    values = {n: Fraction() for n in range(1, 4)}
    records = []
    start = time.monotonic()
    for n in range(4, bound + 1):
        value = positive = negative = Fraction()
        terms = negative_terms = 0
        for parts in partitions4(n):
            term = contribution(parts, factors)
            value += term
            terms += 1
            if term < 0:
                negative += term
                negative_terms += 1
            else:
                positive += term
        values[n] = value
        primitive = sum(
            (Fraction(mobius(d, factors), d) * values[n // d]
             for d in divisors(n)), Fraction()
        )
        records.append({"n": n, "E4": rational_record(value),
                        "primitive_transform": rational_record(primitive),
                        "partition_count": terms,
                        "negative_partition_count": negative_terms,
                        "positive_sum": rational_record(positive),
                        "negative_sum": rational_record(negative)})
        if n % 16 == 0 or value < 0:
            print(json.dumps({"n": n, "E4": str(value),
                              "elapsed_seconds": round(time.monotonic() - start, 2)}), flush=True)
        if value < 0:
            break
    pair10 = {str(k): pair_kernel(k, 10 - k, factors) for k in range(2, 9)}
    assert sum(pair10.values(), Fraction()) / 24 == values[10]
    result = {
        "purpose": "exact bounded probe of the grouped fourth even-order component",
        "script_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "range_inclusive": [4, records[-1]["n"]],
        "stopping_rule": "first negative E4 or requested bound",
        "negative_groups": [row["n"] for row in records if row["E4"]["numerator"] < 0],
        "negative_primitive_transform": [row["n"] for row in records
                                         if row["primitive_transform"]["numerator"] < 0],
        "pair_kernel_degree10": {k: rational_record(v) for k, v in pair10.items()},
        "pair_kernel_sum_equals_24_E4_at_10": True,
        "universal_claim": False,
        "lean_checked": False,
        "records": records,
    }
    output = Path(__file__).with_name(args.output)
    output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k != "records"}), flush=True)


if __name__ == "__main__":
    main()
