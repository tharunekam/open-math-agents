"""Check the 44 arithmetic cases in the A235334 twice-prime-power theorem."""

from math import isqrt


# Entry e-1 is a divisor r with r+n/r nonsquare, or zero for a prime A.
WITNESSES = (
    0, 11, 7, 73, 0, 7, 11, 67, 7, 73, 17, 7, 73, 103, 7, 73,
    11, 7, 17, 89, 7, 11, 17, 7, 73, 239, 7, 23, 12911, 7, 17,
    11, 7, 73, 17, 7, 11, 113, 7, 73, 67, 7, 17, 281,
)


def check():
    limit = 8**24
    case_count = len(WITNESSES)
    if not 2*3**case_count <= limit < 2*3**(case_count + 1):
        raise ValueError("The certificate omits exponents or exceeds the proved bound")

    prime_cases = []
    for exponent, r in enumerate(WITNESSES, start=1):
        u = 2*3**exponent
        a = 2*u**2 - 1
        n = a*(a + 2)
        if r == 0:
            if a < 2 or any(a % d == 0 for d in range(2, isqrt(a) + 1)):
                raise ValueError(f"Composite smaller factor at exponent {exponent}")
            prime_cases.append((exponent, a))
            continue
        if r <= 0 or n % r != 0:
            raise ValueError(f"Invalid factor pair at exponent {exponent}")
        pair_sum = r + n//r
        root = isqrt(pair_sum)
        if not root**2 < pair_sum < (root + 1)**2:
            raise ValueError(f"Square factor-pair sum at exponent {exponent}")
    print(f"{case_count} exponents checked; {case_count-len(prime_cases)} nonsquare pairs.")
    print(f"Prime smaller factors (exponent, A): {prime_cases}")


if __name__ == "__main__":
    check()
