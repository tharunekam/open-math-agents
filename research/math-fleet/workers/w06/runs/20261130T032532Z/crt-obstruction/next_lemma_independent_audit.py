"""Independent finite audit of NEXT_LEMMA.md; not a Lean/kernel check."""
from __future__ import annotations

import hashlib
import json
from collections import Counter
from fractions import Fraction
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PIN = "ee3cf34d4c2b044402b6ee1cb8978a0bb2da8677c4fd9cc829726a75390af2e9"


def factorial_valuation(n: int, p: int) -> int:
    result = 0
    while n:
        n //= p
        result += n
    return result


def central_valuation(n: int, p: int) -> int:
    return factorial_valuation(2 * n, p) - 2 * factorial_valuation(n, p)


def window_valuation(n: int, width: int, p: int) -> int:
    return factorial_valuation(n, p) - factorial_valuation(n - width, p)


def integer_valuation(n: int, p: int) -> int:
    assert n > 0
    result = 0
    while n % p == 0:
        n //= p
        result += 1
    return result


def carry_count(n: int, p: int) -> int:
    carry = total = 0
    while n or carry:
        n, digit = divmod(n, p)
        carry = (2 * digit + carry) // p
        total += carry
    return total


def matrix_coefficients(p: int, digits: int) -> list[int]:
    """Polynomial matrix multiplication; enumeration below uses factorials."""
    h = (p - 1) // 2
    state_zero = [h, 0]
    state_one = [0, h]
    for _ in range(1, digits):
        next_zero = [0] * (len(state_zero) + 1)
        next_one = [0] * (len(state_one) + 1)
        for r in range(len(state_zero)):
            next_zero[r] = (h + 1) * state_zero[r] + h * state_one[r]
            next_one[r + 1] = h * state_zero[r] + (h + 1) * state_one[r]
        state_zero, state_one = next_zero, next_one
    return [a + b for a, b in zip(state_zero, state_one)]


def main() -> None:
    note = (ROOT / "NEXT_LEMMA.md").read_bytes()
    assert hashlib.sha256(note).hexdigest() == PIN
    pairs = [(p, d) for p in (3, 5, 7, 11, 13) for d in range(1, 5)]
    pairs += [(3, d) for d in range(5, 9)]
    pairs += [(5, d) for d in range(5, 7)]
    pairs += [(7, 5)]
    distributions = []
    counts = Counter()
    for p, d in pairs:
        h = (p - 1) // 2
        distribution: Counter[int] = Counter()
        representatives: dict[int, tuple[int, int]] = {}
        for q in range(1, p**d):
            if q % p == 0:
                continue
            r = central_valuation(q, p)
            assert r == carry_count(q, p)
            distribution[r] += 1
            if r not in representatives:
                representatives[r] = (q, q)
            else:
                representatives[r] = (representatives[r][0], q)
            counts["enumerated_unit_quotients"] += 1
        actual = [distribution[r] for r in range(d + 1)]
        matrix = matrix_coefficients(p, d)
        assert actual == matrix
        assert actual == actual[::-1]
        total = (p - 1) * p ** (d - 1)
        assert sum(actual) == total
        assert actual[0] == h * (h + 1) ** (d - 1)
        assert Fraction(actual[0], total) == Fraction(1, 2) * Fraction(p + 1, 2 * p) ** (d - 1)
        for e in range(1, d + 3):
            bad = sum(actual[:e])
            bound = h * (h + 1) ** (d - 1) * sum(comb(d, r) for r in range(min(e - 1, d) + 1))
            assert bad <= bound
            if e > d:
                assert bad == total
            counts["exponent_bound_checks"] += 1
        distributions.append({"p": p, "d": d, "unit_classes": total, "coefficients": actual,
                              "e1_bad_fraction": str(Fraction(actual[0], total))})

        # Check every realized carry count, at both its first and last representative.
        # The counts are evaluated by factorial valuations, not by the recurrence.
        for r, ends in representatives.items():
            for q in sorted(set(ends)):
                for e in range(1, d + 3):
                    for width, j in sorted({(1, 0), (h + 1, 0), (h + 1, h)}):
                        a = j + p**e * q
                        modulus = p ** (e + d)
                        assert a >= width and a < modulus
                        assert central_valuation(a, p) == r
                        assert window_valuation(a, width, p) == e
                        counts["canonical_prime_payment_checks"] += 1
                        for k in sorted({0, 1, 2, p - 1, p, p + 1, p * p - 1}):
                            n = a + k * modulus
                            vn = central_valuation(n, p)
                            assert vn >= r
                            assert window_valuation(n, width, p) == e
                            if r >= e:
                                assert vn >= e
                            counts["arbitrary_higher_digit_lift_checks"] += 1
                        if r < e:
                            for t in (1, 2, 4, 7):
                                n = a + p ** (e + d + t)
                                assert (n - a) % modulus == 0
                                assert central_valuation(n, p) == r
                                assert window_valuation(n, width, p) == e
                                counts["isolated_high_digit_failure_lifts"] += 1

    # Check the valuation identity without digit logic or Legendre's formula.
    for p in (3, 5, 7, 11, 13):
        h = (p - 1) // 2
        for e in (1, 2):
            for q in range(1, p):
                for j in (0, h):
                    n = j + p**e * q
                    exact_binomial = comb(2 * n, n)
                    assert integer_valuation(exact_binomial, p) == central_valuation(n, p)
                    product = 1
                    for offset in range(h + 1):
                        product *= n - offset
                    assert integer_valuation(product, p) == e
                    counts["direct_integer_binomial_and_window_checks"] += 1

    result = {"status": "PASS", "note_sha256": PIN,
              "method": "Exhaustive p-unit q enumeration using factorial valuations, compared with matrix coefficients and independent digit simulation; direct exact binomial values for small canonical cases.",
              "counts": dict(counts), "distributions": distributions,
              "compiler_run": False, "kernel_checked": False,
              "limits": ["Finite computational corroboration, not a proof of all inputs.",
                         "No all-prime or unprescribed-prime tail conclusion."]}
    out = ROOT / "NEXT_LEMMA_ENUMERATION.json"
    out.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": "PASS", "counts": dict(counts), "parameter_pairs": len(pairs),
                      "note_sha256": PIN, "audit_sha256": hashlib.sha256(out.read_bytes()).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()
