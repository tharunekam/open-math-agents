"""Independent exact audit of the all-even block and finite sign certificate."""

from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
import hashlib
from itertools import combinations
import json
from math import comb, prod
from pathlib import Path

from verify_degree106 import primes_through, valuation, ramanujan_prime_power, rational


def ordered_composition_aggregate(n):
    primes = primes_through(n)
    exponents = {p: valuation(n, p) + 1 for p in primes}
    values = {
        (p, v, k): ramanujan_prime_power(p, v, k)
        for p in primes
        for v in range(exponents[p] + 1)
        for k in range(1, n - 2)
    }

    @lru_cache(None)
    def moment(parts):
        answer = Fraction(1)
        for p in primes:
            local = sum(
                (
                    Fraction(prod(values[p, v, k] for k in parts), p**v)
                    for v in range(exponents[p] + 1)
                ),
                Fraction(),
            )
            answer *= local / (1 + Fraction(1, p))
        return answer

    aggregated = defaultdict(Fraction)
    count = 0
    # Choose the three cut positions among n-1 slots, then obtain all four parts.
    for a, b, c in combinations(range(1, n), 3):
        parts = (a, b - a, c - b, n - c)
        key = tuple(sorted(parts))
        aggregated[key] += moment(key) / (24 * prod(parts))
        count += 1
    assert count == comb(n - 1, 3)
    return dict(aggregated), count


def main():
    directory = Path(__file__).parent
    input_paths = [
        directory.parent / "certify_106.py",
        directory.parent / "COUNTEREXAMPLE_106.json",
    ]
    input_hashes = {
        p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in input_paths
    }
    terms106, count106 = ordered_composition_aggregate(106)
    terms53, count53 = ordered_composition_aggregate(53)
    scale = 10**9
    lower = upper = 0
    buckets = defaultdict(lambda: [0, 0, 0])
    for parts, term in terms106.items():
        # divmod uses floor quotient and nonnegative remainder, even for negative
        # numerators; ceiling is floor plus one exactly when remainder is nonzero.
        floor, remainder = divmod(scale * term.numerator, term.denominator)
        ceiling = floor + int(remainder != 0)
        assert Fraction(floor, scale) <= term <= Fraction(ceiling, scale)
        lower += floor
        upper += ceiling
        bucket = buckets[parts[0]]
        bucket[0] += 1
        bucket[1] += floor
        bucket[2] += ceiling

    exact = sum(terms106.values(), Fraction())
    half = sum(terms53.values(), Fraction())
    all_even = sum(
        (term for parts, term in terms106.items() if all(k % 2 == 0 for k in parts)),
        Fraction(),
    )
    assert all_even == Fraction(-5, 16) * half
    assert half > 0
    assert exact - all_even > 0
    assert lower <= scale * exact <= upper < 0

    # Verify the structural scaling partition by partition, in addition to totals.
    for parts, term in terms53.items():
        assert terms106[tuple(2 * k for k in parts)] == Fraction(-5, 16) * term

    expected = json.loads(input_paths[1].read_text())
    assert exact == Fraction(**expected["exact_E4"])
    assert half == Fraction(**expected["E4_at_53"])
    assert all_even == Fraction(**expected["all_even_contribution"])
    assert exact - all_even == Fraction(**expected["remaining_contribution"])
    assert len(terms53) == expected["all_even_partition_count"]
    assert lower == expected["sum_floor_scaled"] == -2200776
    assert upper == expected["sum_ceil_scaled"] == -2192271
    actual_buckets = [
        {
            "smallest_part": key,
            "partitions": row[0],
            "sum_floor_scaled": row[1],
            "sum_ceil_scaled": row[2],
        }
        for key, row in sorted(buckets.items())
    ]
    assert actual_buckets == expected["buckets_by_smallest_part"]
    assert input_hashes == {
        p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in input_paths
    }

    result = {
        "reviewer_role": "independent arithmetic verifier",
        "repository_scope": "tharunekam/open-math-agents",
        "purpose": "independent all-even scaling and integer sign certificate audit",
        "enumeration": "three cut positions, aggregating all ordered compositions",
        "local_method": "direct prime-power Ramanujan Mobius divisor sums",
        "ordered_compositions_at_106": count106,
        "ordered_compositions_at_53": count53,
        "partition_count_at_106": len(terms106),
        "partition_count_at_53": len(terms53),
        "E4_at_106": rational(exact),
        "E4_at_53": rational(half),
        "all_even_contribution": rational(all_even),
        "remaining_contribution": rational(exact - all_even),
        "all_1089_doubling_identities_match": True,
        "scale": scale,
        "sum_floor_scaled": lower,
        "sum_ceil_scaled": upper,
        "all_26_certificate_buckets_match": True,
        "inputs_sha256": input_hashes,
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "shared_direct_ramanujan_module_sha256": hashlib.sha256(
            directory.joinpath("verify_degree106.py").read_bytes()
        ).hexdigest(),
        "floating_point_used": False,
        "full_target_counterexample": False,
        "lean_checked": False,
    }
    destination = directory / "INDEPENDENT_CERTIFICATE.json"
    destination.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
