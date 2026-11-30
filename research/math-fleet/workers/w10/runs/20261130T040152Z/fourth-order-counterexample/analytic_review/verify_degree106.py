"""Independent ordered-composition verification of the fourth-order group.

The local moments are calculated from the defining Mobius divisor sum for
prime-power Ramanujan sums.  The closed minimum-valuation formula from the
original probe is not used.
"""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
import hashlib
import json
from math import comb, prod
from pathlib import Path
from time import perf_counter


N = 106


def primes_through(n):
    primes = []
    for k in range(2, n + 1):
        if all(k % p for p in primes if p * p <= k):
            primes.append(k)
    return primes


def valuation(n, p):
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def mobius_prime_power(exponent):
    if exponent == 0:
        return 1
    if exponent == 1:
        return -1
    return 0


def ramanujan_prime_power(p, exponent, k):
    # Sum h * mu(p**exponent / h) over h dividing gcd(p**exponent, k).
    return sum(
        p**j * mobius_prime_power(exponent - j)
        for j in range(exponent + 1)
        if k % (p**j) == 0
    )


def rational(value):
    return {"numerator": value.numerator, "denominator": value.denominator}


def main():
    started = perf_counter()
    directory = Path(__file__).parent
    original_script = directory.parent / "probe_fourth.py"
    original_result = directory.parent / "FOURTH_PROBE.json"
    input_hashes = {
        p.name: hashlib.sha256(p.read_bytes()).hexdigest()
        for p in (original_script, original_result)
    }
    primes = primes_through(N)
    exponents = {p: valuation(N, p) + 1 for p in primes}
    ramanujan = {
        (p, v, k): ramanujan_prime_power(p, v, k)
        for p in primes
        for v in range(exponents[p] + 1)
        for k in range(1, N - 2)
    }

    @lru_cache(None)
    def moment(sorted_parts):
        answer = Fraction(1)
        # Every prime through N is included, even when its factor is 1.
        for p in primes:
            local = sum(
                (
                    Fraction(
                        prod(ramanujan[p, v, k] for k in sorted_parts),
                        p**v,
                    )
                    for v in range(exponents[p] + 1)
                ),
                Fraction(),
            )
            answer *= local / (1 + Fraction(1, p))
        return answer

    total = Fraction()
    positive = Fraction()
    negative = Fraction()
    ordered_counts = Counter()
    partitions = {}
    composition_count = 0
    # Ordered compositions; no partition multiplicity or z_lambda formula.
    for k1 in range(1, N - 2):
        for k2 in range(1, N - k1 - 1):
            for k3 in range(1, N - k1 - k2):
                k4 = N - k1 - k2 - k3
                assert k4 > 0
                parts = (k1, k2, k3, k4)
                key = tuple(sorted(parts))
                mixed_moment = moment(key)
                contribution = mixed_moment / (24 * prod(parts))
                total += contribution
                if contribution > 0:
                    positive += contribution
                    ordered_counts["positive"] += 1
                elif contribution < 0:
                    negative += contribution
                    ordered_counts["negative"] += 1
                else:
                    ordered_counts["zero"] += 1
                partitions[key] = mixed_moment
                composition_count += 1

    assert composition_count == comb(N - 1, 3)
    assert total == positive + negative
    assert total < 0

    # Compare only after completing the independent computation.
    original = json.loads(original_result.read_text())
    record = next(row for row in original["records"] if row["n"] == N)
    assert total == Fraction(**record["E4"])
    assert positive == Fraction(**record["positive_sum"])
    assert negative == Fraction(**record["negative_sum"])
    assert len(partitions) == record["partition_count"]
    assert sum(value < 0 for value in partitions.values()) == record["negative_partition_count"]
    assert input_hashes == {
        p.name: hashlib.sha256(p.read_bytes()).hexdigest()
        for p in (original_script, original_result)
    }

    result = {
        "reviewer_role": "independent arithmetic verifier",
        "repository_scope": "tharunekam/open-math-agents",
        "purpose": "verify_one_negative_complete_fourth_order_group",
        "n": N,
        "enumeration": "all ordered positive four-part compositions",
        "local_method": "direct prime-power Ramanujan Mobius divisor sums",
        "closed_K_formula_used": False,
        "primes": primes,
        "prime_exponents_in_M": exponents,
        "ordered_composition_count": composition_count,
        "ordered_sign_counts": dict(ordered_counts),
        "distinct_partition_count": len(partitions),
        "negative_partition_count": sum(value < 0 for value in partitions.values()),
        "E4": rational(total),
        "positive_sum": rational(positive),
        "negative_sum": rational(negative),
        "all_compared_values_match": True,
        "inputs_sha256": input_hashes,
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "elapsed_seconds": round(perf_counter() - started, 3),
        "claim_first_negative_degree": False,
        "full_target_counterexample": False,
        "lean_checked": False,
    }
    destination = directory / "INDEPENDENT_DEGREE106.json"
    destination.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
