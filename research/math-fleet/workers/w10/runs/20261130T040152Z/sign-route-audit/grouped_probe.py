"""Finite exact probe of grouping Ramanujan contributions by even length."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
import hashlib
import json
from math import factorial, prod
from pathlib import Path
from check_moments import factor, partitions


@lru_cache(None)
def valuation(k, p):
    result = 0
    while k % p == 0:
        result += 1
        k //= p
    return result


def contribution(n, parts, primes):
    length = len(parts)
    factors = []
    for p in primes:
        values = [valuation(k, p) for k in parts]
        minimum = min(values)
        count = values.count(minimum)
        # p times the local sum; v_p(n*primorial(n)) >= minimum+1.
        local = p + (p - 1) ** length * sum(
            p ** (j * (length - 1)) for j in range(minimum)
        ) + (-1) ** count * (p - 1) ** (length - count) * p ** (minimum * (length - 1))
        factors.append(local)
    denominator = prod(k ** count * factorial(count) for k, count in Counter(parts).items())
    return Fraction(n * prod(factors), denominator)


def main():
    records = []
    for n in range(2, 33):
        primes = [p for p in range(2, n + 1) if factor(p) == ((p, 1),)]
        groups = {}
        for parts in partitions(n):
            if len(parts) % 2:
                continue
            length = len(parts)
            groups[length] = groups.get(length, Fraction(0)) + contribution(n, parts, primes)
        total = sum(groups.values())
        records.append({
            "n": n,
            "groups": [{"length": k, "numerator": v.numerator, "denominator": v.denominator}
                       for k, v in sorted(groups.items())],
            "total": {"numerator": total.numerator, "denominator": total.denominator},
        })
    known = json.loads(Path(__file__).with_name("EXACT_ARITHMETIC.json").read_text())
    for row in known["partition_table"]:
        assert contribution(10, tuple(row["partition"]), [2, 3, 5, 7]) == Fraction(**row["contribution"])
    negatives = [{"n": row["n"], **g} for row in records for g in row["groups"] if g["numerator"] < 0]
    result = {
        "schema_version": 1, "purpose": "finite_probe_of_even_length_group_positivity",
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "range_inclusive": [2, 32],
        "index10_matches_all_independently_enumerated_partition_terms": True,
        "negative_groups": negatives, "records": records,
        "universal_claim": False, "lean_checked": False,
    }
    Path(__file__).with_name("GROUPED_PROBE.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k != "records"}))


if __name__ == "__main__":
    main()
