#!/usr/bin/env python3
"""Targeted probe: positivity after grouping logarithmic moments by order.

The tested mechanism is that for each even s, the degree-n coefficient in the
normalized mean of (log C_d)^s/s! is nonnegative. Stop at a counterexample.
This is not an audit of the earlier integrality involution.
"""
from fractions import Fraction
from math import factorial, prod
from pathlib import Path
import json


def partitions(n, minimum=1):
    if n == 0:
        yield ()
    for j in range(minimum, n + 1):
        for count in range(1, n // j + 1):
            rem = n - j * count
            if rem == 0:
                yield ((j, count),)
            elif rem > j:
                for tail in partitions(rem, j + 1):
                    yield ((j, count),) + tail


def valuation(n, p):
    a = 0
    while n % p == 0:
        n //= p
        a += 1
    return a


def joint_moment(partition):
    parts = [j for j, count in partition for _ in range(count)]
    s = len(parts)
    assert s > 0 and s % 2 == 0
    primes = [p for p in range(2, max(parts) + 1)
              if all(p % a for a in range(2, int(p ** 0.5) + 1))]
    result = Fraction(1)
    for p in primes:
        if not any(j % p == 0 for j in parts):
            continue
        vals = [valuation(j, p) for j in parts]
        a = min(vals)
        k = vals.count(a)
        local = Fraction(1)
        for v in range(1, a + 1):
            local += Fraction((p ** (v - 1) * (p - 1)) ** s, p ** v)
        local += Fraction((-p ** a) ** k * (p ** a * (p - 1)) ** (s - k),
                          p ** (a + 1))
        result *= local * Fraction(p, p + 1)
    return result


def main():
    rows = []
    first_negative_term = None
    first_negative_order = None
    for n in range(2, 31):
        groups = {}
        terms = {}
        for partition in partitions(n):
            s = sum(count for _, count in partition)
            if s % 2:
                continue
            z = prod(j ** count * factorial(count) for j, count in partition)
            term = joint_moment(partition) / z
            groups[s] = groups.get(s, Fraction(0)) + term
            terms.setdefault(s, []).append((partition, term))
            if term < 0 and first_negative_term is None:
                first_negative_term = {"n": n, "order": s,
                                       "partition": partition, "contribution": str(term)}
        total = sum(groups.values(), Fraction(0))
        if n in {2, 3, 4}:
            assert total == {2: Fraction(1, 2), 3: Fraction(1, 6),
                             4: Fraction(1, 3)}[n]
        rows.append({"n": n, "e_n": str(total),
                     "groups": {str(s): str(value) for s, value in sorted(groups.items())}})
        bad = [s for s, value in groups.items() if value < 0]
        if bad:
            s = min(bad)
            first_negative_order = {
                "n": n, "order": s, "group_total": str(groups[s]),
                "terms": [{"partition": p, "contribution": str(value)}
                          for p, value in terms[s]],
            }
            break
    result = {"hypothesis": "Every fixed even logarithmic-moment order is coefficientwise nonnegative",
              "status": "refuted" if first_negative_order else "not_refuted_in_bounded_probe",
              "first_negative_individual_term": first_negative_term,
              "first_negative_order_group": first_negative_order,
              "rows": rows,
              "limitation": "Exact finite experiment; does not prove or refute e_n >= 0 universally."}
    path = Path(__file__).with_suffix('.json')
    path.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({k: v for k, v in result.items() if k != 'rows'}, indent=2))
    print('Rows computed:', len(rows), 'Last n:', rows[-1]['n'])


if __name__ == '__main__':
    main()
