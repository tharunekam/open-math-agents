"""Verify corrected A235334 H1 at u = 3 p^e using exact integer arithmetic."""

from math import gcd, isqrt


def require(condition, message):
    if not condition:
        raise ValueError(message)


def trial_prime(n):
    return n >= 2 and all(n % d != 0 for d in range(2, isqrt(n) + 1))


# Increasing Lucas certificates. Every factor of q-1 is proved at an earlier entry.
LUCAS = (
    (2, 1), (3, 2), (5, 2), (7, 3), (11, 2), (13, 2), (23, 5), (31, 3),
    (37, 2), (41, 6), (43, 3), (67, 2), (79, 3), (101, 2), (173, 2),
    (347, 2), (18131, 7), (25679, 11), (285823, 3), (1258291, 2),
    (10631107, 2), (13147859, 2), (63786643, 7), (184070027, 2),
    (79164837199871, 11), (83010348331692982271, 11),
)


def certify_primes():
    certified = [2]
    for q, a in LUCAS[1:]:
        require(q > certified[-1] and pow(a, q - 1, q) == 1, f"Lucas test at {q}")
        rest = q - 1
        for r in certified:
            if rest % r != 0:
                continue
            require(gcd(pow(a, (q - 1)//r, q) - 1, q) == 1, f"Order at {q},{r}")
            while rest % r == 0:
                rest //= r
        require(rest == 1, f"Unproved factors of {q}-1")
        certified.append(q)
    return set(certified)


def check_factor_case(v, divisor, certified):
    u = 3*v
    a = 2*u*u - 1
    if divisor == 0:
        require(a in certified or trial_prime(a), f"Composite claimed prime {a}")
        return
    n = a*(a + 2)
    require(divisor > 0 and n % divisor == 0, f"Invalid divisor at v={v}")
    value = divisor + n//divisor
    require(isqrt(value)**2 != value, f"Square complementary sum at v={v}")


# Entry e-1 addresses v=2^e. Zero selects the direct primality check.
EVEN_BASE = (
    0,7,0,11,7,17,41,7,11,17,7,17,137,7,47,17,7,17,11,7,0,17,7,11,
    131,7,19,17,7,17,0,7,558528097,11,7,17,41,7,11,17,7,17,67,7,19,
    17,7,17,11,7,59,17,7,11,73,7,41,17,7,17,47,7,19,11,7,17,41,7,
    11,17,7,17,73,7,743,17,7,17,11,7,19,17,7,11,
)


def potential_roots(b, t, h):
    """Return all positive integer J solving the required quadratic."""
    k = 3

    def polynomial(j):
        return (h**4*b*b*j*j
                + 4*k**4*t**4*(2*k*k*j - 1 - b*b)**2
                - 4*h*h*t*t*b*(k*k*j + 1)*(b*b + 2*k*k*j - 1))

    constant = polynomial(0)
    leading = (h*h*b - 4*k**4*t*t)**2
    linear = polynomial(1) - leading - constant
    require(leading > 0 and polynomial(-1) == leading-linear+constant,
            "Invalid quadratic coefficients")
    discriminant = linear*linear - 4*leading*constant
    if discriminant < 0 or isqrt(discriminant)**2 != discriminant:
        return []
    roots = set()
    for numerator in (-linear + isqrt(discriminant), -linear - isqrt(discriminant)):
        if numerator % (2*leading) == 0:
            j = numerator // (2*leading)
            if j > 0:
                require(polynomial(j) == 0, "Invalid quadratic root")
                roots.add(j)
    return roots


def check_odd_bases():
    checked = 0
    for t in range(1, 75, 2):
        for coefficient in range(2, 347, 2):
            for sign in (-1, 1):
                b = coefficient*t*t + sign
                if b < 17 or b % 8 != 1 or not trial_prime(b):
                    continue
                for h in range(2, 65, 2):
                    if h*h*b > 17*3**4*t*t or (h*h*coefficient - 2*3**4) % (t*t):
                        continue
                    checked += 1
                    for j in potential_roots(b, t, h):
                        v = isqrt(j)
                        if v*v != j or v <= 12 or v % 2 == 0 or v % (t*t) != 0:
                            continue
                        a = 18*j - 1
                        require(a % b != 0 or b*b >= a,
                                f"Unresolved v={v}, t={t}, B={b}, h={h}")
    return checked


if __name__ == "__main__":
    certified = certify_primes()
    require(3*2**len(EVEN_BASE) <= 12**24 < 3*2**(len(EVEN_BASE) + 1),
            "Incomplete exponent interval for the even base")
    for exponent, divisor in enumerate(EVEN_BASE, start=1):
        check_factor_case(2**exponent, divisor, certified)
    for v, divisor in ((3, 7), (5, 0), (7, 0), (9, 31), (11, 7)):
        check_factor_case(v, divisor, certified)
    print(f"Certified Lucas primes: {len(certified)}")
    print(f"Powers of 2 checked: {len(EVEN_BASE)}")
    print("Odd prime powers v <= 12 checked: 5")
    print(f"Admissible quadratics above v=12: {check_odd_bases()}; surviving cases: 0")
