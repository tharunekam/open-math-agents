#!/usr/bin/env python3
"""Exact finite checks for the universal progression-obstruction argument.

This is reproducibility/debugging evidence, not a Lean verdict or an infinite
proof. It constructs one endpoint for a specified prime; it does not repeat the
old blind 100001-endpoint search for an Erdős 396 witness.
"""
import json
from math import comb, gcd, isqrt, prod


def is_prime(n):
    if n < 2:
        return False
    return all(n % d for d in range(2, isqrt(n) + 1))


def next_prime(n):
    n += 1
    while not is_prime(n):
        n += 1
    return n


def vp(n, p):
    assert n > 0 and p >= 2
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def binomial_vp_floor(n, p):
    q, result = p, 0
    while q <= 2 * n:
        result += (2 * n) // q - 2 * (n // q)
        q *= p
    return result


def binomial_vp_carries(n, p):
    carry = total = 0
    while n or carry:
        digit = n % p
        n //= p
        carry = int(2 * digit + carry >= p)
        total += carry
    return total


def construct(A, a, L, q):
    assert A >= 1 and L >= 1 and is_prime(q)
    assert q > 2 * max(A, L)
    assert gcd(q, A) == 1
    t = (a * pow(q, -1, A)) % A if A > 1 else 0
    if t == 0:
        t = A
    n = q * t
    assert 1 <= t <= A and q <= n <= A * q
    assert n >= L and n % A == a % A
    assert q * q > 2 * n and q > 2 * (L - 1)
    need = sum(vp(n - j, q) for j in range(L))
    have_floor = binomial_vp_floor(n, q)
    have_carries = binomial_vp_carries(n, q)
    assert need == 1 and have_floor == have_carries == 0
    if n <= 200:
        C = comb(2 * n, n)
        assert vp(C, q) == 0
        assert C % prod(n - j for j in range(L)) != 0
    return {"A": A, "a": a % A, "L": L, "q": q, "t": t, "n": n,
            "rogue_prime_product_valuation": need,
            "rogue_prime_binomial_valuation": have_floor}


def crt_pair(a, A, b, B):
    assert gcd(A, B) == 1
    u = ((b - a) * pow(A, -1, B)) % B
    result = (a + A * u) % (A * B)
    assert result % A == a % A and result % B == b % B
    return result, A * B


def audit():
    count = zero_classes = unit_modulus = direct_count = 0
    for A in range(1, 31):
        for a in range(A):
            for L in range(1, 21):
                q = next_prime(2 * max(A, L))
                for _ in range(2):
                    row = construct(A, a, L, q)
                    count += 1
                    zero_classes += int(a == 0)
                    unit_modulus += int(A == 1)
                    direct_count += int(row["n"] <= 200)
                    q = next_prime(q)

    # A CRT class where 2 and 3 are paid by low-block alignment,
    # p=5 appears with exponent 1 at offset 3, and p=7 appears with
    # exponent 2 at offset 1 with a quotient supplying two carries.
    a, A = 71, 72
    a, A = crt_pair(a, A, 8, 25)
    a, A = crt_pair(a, A, 1226, 2401)
    assert A == 4321800
    examples = []
    q = next_prime(2 * A)
    for _ in range(3):
        row = construct(A, a, 4, q)
        n = row["n"]
        selected = []
        for p in [2, 3, 5, 7]:
            need = sum(vp(n - j, p) for j in range(4))
            have = binomial_vp_floor(n, p)
            assert have == binomial_vp_carries(n, p) and need <= have
            selected.append({"p": p, "need": need, "have": have})
        assert vp(n - 3, 5) == 1
        assert vp(n - 1, 7) == 2
        row["selected_primes_paid"] = selected
        examples.append(row)
        q = next_prime(q)

    return {
        "finite_progression_cases": count,
        "zero_residue_cases": zero_classes,
        "modulus_one_cases": unit_modulus,
        "direct_binomial_divisibility_crosschecks": direct_count,
        "crt_payment_and_fresh_prime_failure_examples": examples,
        "universal_proof_is_in": "PROGRESSION_OBSTRUCTION.md",
        "lean_verified": False,
        "catalog_obligations_closed": 0,
    }


if __name__ == "__main__":
    print(json.dumps(audit(), indent=2))
