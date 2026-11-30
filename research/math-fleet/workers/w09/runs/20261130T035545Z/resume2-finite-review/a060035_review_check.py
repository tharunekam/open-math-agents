"""Independent arithmetic review of the supplied exact finite H1 statement.

Scope: n in [9, 48]. This script is not a Lean kernel check and does not
address the n > 48 tail or the full conjecture.
"""

from pathlib import Path
import hashlib
import json


def base3_digits_lsf(value: int) -> list[int]:
    """Return base-three digits in least-significant-first order."""
    assert value >= 0
    digits = []
    while value:
        value, digit = divmod(value, 3)
        digits.append(digit)
    return digits


def main() -> None:
    witnesses = []
    for n in range(9, 49):
        power = 2**n
        digits = base3_digits_lsf(power)
        assert all(0 <= digit < 3 for digit in digits)
        assert digits[-1] != 0
        assert sum(digit * 3**i for i, digit in enumerate(digits)) == power
        assert 2 in digits
        index = digits.index(2)
        divisor = 3**index
        quotient, remainder = divmod(power, divisor)
        assert quotient % 3 == 2
        assert 0 <= remainder < divisor
        witnesses.append(
            {
                "n": n,
                "power_of_two": power,
                "ternary_msf": "".join(map(str, reversed(digits))),
                "number_of_ternary_digits": len(digits),
                "digit_two_index_lsf": index,
                "divisor": divisor,
                "quotient": quotient,
                "remainder": remainder,
                "quotient_mod_three": quotient % 3,
            }
        )

    small_exceptions = [
        n for n in range(49) if 2 not in base3_digits_lsf(2**n)
    ]
    result = {
        "supplied_exact_statement": "forall n : Nat, n <= 48 -> 8 < n -> 2 in Nat.digits 3 (2^n)",
        "checked_exponents": {"first": 9, "last": 48, "count": 40},
        "all_finite_cases_pass": True,
        "largest_integer": 2**48,
        "maximum_ternary_digits": max(w["number_of_ternary_digits"] for w in witnesses),
        "exceptions_in_0_through_48": small_exceptions,
        "tail_checked": False,
        "lean_compilation_claimed": False,
        "witnesses": witnesses,
    }
    output = Path(__file__).with_name("a060035_arithmetic_review.json")
    output.write_text(json.dumps(result, indent=2) + "\n")
    print(
        json.dumps(
            {
                **{key: value for key, value in result.items() if key != "witnesses"},
                "first_witness": witnesses[0],
                "last_witness": witnesses[-1],
                "output_file": str(output),
                "output_sha256": hashlib.sha256(output.read_bytes()).hexdigest(),
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
