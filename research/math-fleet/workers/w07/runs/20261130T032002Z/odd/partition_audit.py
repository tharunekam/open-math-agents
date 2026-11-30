#!/usr/bin/env python3
"""Bounded exact audit of the new partition involution, n=5..16 only.

This checks the finite instances of PARTITION_INTEGRALITY.md. It is not a
universal proof, not a Lean/kernel check, and not a nonnegativity proof.
The coefficient reconstruction uses generalized-binomial partition sums,
independent of the parent worker's truncated-cyclotomic multiplication code.
"""

from datetime import datetime, timezone
from functools import lru_cache
from hashlib import sha256
from math import gcd, lcm, prod
from pathlib import Path
import json


EXPECTED_B = {
    5: 45, 6: 126, 7: 224, 8: 1344, 9: 684, 10: 1116,
    11: 4752, 12: 23760, 13: 56784, 14: 286944, 15: 164664, 16: 281472,
}


def primes_to(n):
    return [p for p in range(2, n + 1)
            if all(p % a for a in range(2, int(p ** 0.5) + 1))]


def valuation(value, prime):
    result = 0
    while value % prime == 0:
        value //= prime
        result += 1
    return result


def divisors_from_known_primes(value, primes):
    ds = [1]
    for p in primes:
        exponent = valuation(value, p)
        ds = [d * p ** a for d in ds for a in range(exponent + 1)]
    return sorted(ds)


def partitions(n, minimum=1):
    """Yield each partition once, as a tuple of (part, multiplicity)."""
    if n == 0:
        yield ()
        return
    for part in range(minimum, n + 1):
        for multiplicity in range(1, n // part + 1):
            remainder = n - part * multiplicity
            if remainder == 0:
                yield ((part, multiplicity),)
            elif remainder > part:
                for tail in partitions(remainder, part + 1):
                    yield ((part, multiplicity),) + tail


def binomial_factor(z, multiplicity):
    """(-1)^m binom(z,m), z in {-1,0,1}, m>0."""
    assert multiplicity > 0 and z in (-1, 0, 1)
    if z == -1:
        return 1
    if z == 0:
        return 0
    return -1 if multiplicity == 1 else 0


def audit_one(n):
    primes = primes_to(n)
    odd_primes = [p for p in primes if p != 2]
    assert sum(odd_primes) > n
    M = n * prod(primes)
    ds = divisors_from_known_primes(M, primes)
    critical = [d for d in ds if (M // d) % 2 == 1]

    @lru_cache(None)
    def mobius(value):
        result = 1
        for p in primes:
            if value % (p * p) == 0:
                return 0
            if value % p == 0:
                result = -result
                value //= p
        assert value == 1
        return result

    def coefficient_factors(d, partition):
        values = [mobius(d // j) if d % j == 0 else 0
                  for j, _ in partition]
        plus = prod(binomial_factor(z, count)
                    for z, (_, count) in zip(values, partition))
        minus = prod(binomial_factor(-z, count)
                     for z, (_, count) in zip(values, partition))
        return plus, minus, tuple(values)

    partition_count = 0
    orbit_count = 0
    nonzero_orbit_count = 0
    factor_swap_checks = 0
    numerator = 0
    observed_partitions = set()

    for partition in partitions(n):
        assert partition not in observed_partitions
        observed_partitions.add(partition)
        assert sum(j * count for j, count in partition) == n
        partition_count += 1
        support = [j for j, _ in partition]
        g = gcd(*support)
        L = lcm(*support)
        assert n % g == 0
        available = [p for p in odd_primes if (L // g) % p != 0]
        assert available, (n, partition, L, g)
        p = available[0]
        a = valuation(g, p)
        assert all(valuation(j, p) == a for j in support)
        assert valuation(M, p) >= a + 1

        factors = {d: coefficient_factors(d, partition) for d in ds}
        numerator += sum((M // d) * (factors[d][0] + factors[d][1])
                         for d in ds)
        admissible = {d for d in critical if all(factors[d][2])}
        for d in critical:
            if d not in admissible:
                assert factors[d][0] == factors[d][1] == 0

        def toggle(d):
            exponent = valuation(d, p)
            assert exponent in (a, a + 1)
            return d * p if exponent == a else d // p

        partition_critical_sum = 0
        for d in sorted(admissible):
            partner = toggle(d)
            assert partner != d and partner in admissible
            assert toggle(partner) == d
            assert M % partner == 0 and (M // partner) % 2 == 1
            plus, minus, values = factors[d]
            p_plus, p_minus, p_values = factors[partner]
            assert p_values == tuple(-z for z in values)
            assert (p_plus, p_minus) == (minus, plus)
            factor_swap_checks += 1
            partition_critical_sum += plus + minus
            if d < partner:
                orbit_count += 1
                if plus + minus:
                    nonzero_orbit_count += 1
        assert partition_critical_sum % 2 == 0

    # Independent dynamic-program count checks that the generator covered all
    # partitions rather than merely producing distinct valid partitions.
    counts = [0] * (n + 1)
    counts[0] = 1
    for part in range(1, n + 1):
        for total in range(part, n + 1):
            counts[total] += counts[total - part]
    assert partition_count == counts[n]
    assert numerator == 2 * EXPECTED_B[n], (n, numerator)
    return {
        "n": n, "M": M, "partitions": partition_count,
        "divisors": len(ds), "critical_divisors": len(critical),
        "admissible_pair_orbits": orbit_count,
        "nonzero_pair_orbits": nonzero_orbit_count,
        "individual_factor_swap_checks": factor_swap_checks,
        "reconstructed_2b": numerator, "reconstructed_b": numerator // 2,
    }


def main():
    directory = Path(__file__).resolve().parent
    note = directory / "PARTITION_INTEGRALITY.md"
    rows = [audit_one(n) for n in range(5, 17)]
    result = {
        "status": "passed_finite_audit",
        "timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "scope": "n=5..16 inclusive; exact integer partition/binomial arithmetic",
        "proof_note_sha256": sha256(note.read_bytes()).hexdigest(),
        "script_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "rows": rows,
        "totals": {
            key: sum(row[key] for row in rows)
            for key in ("partitions", "admissible_pair_orbits",
                        "nonzero_pair_orbits", "individual_factor_swap_checks")
        },
        "limitations": [
            "Finite audit is not a universal proof.",
            "No Lean or kernel check was performed.",
            "The range was fixed at n=5..16; no extrapolation is certified.",
            "Positive listed values do not prove universal nonnegativity.",
        ],
        "expected_value_source": "https://oeis.org/A086811",
    }
    report = json.dumps(result, indent=2) + "\n"
    (directory / "partition_audit.json").write_text(report)
    log = "Finite partition audit passed for n=5..16.\n"
    log += "All valid partitions enumerated and checked against a separate count.\n"
    log += "Each admissible divisor toggle preserves its domain and swaps coefficient factors.\n"
    log += "Weighted partition sums reconstruct every listed b(n) exactly.\n"
    log += json.dumps(result["totals"], sort_keys=True) + "\n"
    log += "This is neither a universal proof nor a Lean/kernel check.\n"
    (directory / "partition_audit.log").write_text(log)
    print(report, end="")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Refusing to run with Python optimization: audit assertions must remain enabled.")
    main()
