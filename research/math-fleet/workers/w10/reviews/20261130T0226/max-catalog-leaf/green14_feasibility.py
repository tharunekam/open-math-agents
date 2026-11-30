"""Reproduce the Green14 fixed-color CNF and summarize binary LRAT traces."""

import argparse
import collections
import hashlib
import json
from pathlib import Path


def clauses():
    # Variables 1 through 217 encode the colors at positions 0 through 216.
    endpoint = 217
    for length, sign in [(3, -1), (15, 1)]:
        for step in range(1, (endpoint - 1) // (length - 1) + 1):
            for start in range(endpoint - (length - 1) * step):
                yield [sign * (1 + start + i * step) for i in range(length)]

    for position in range(108, 119):
        yield [-(position + 1)]
    yield [119 + 1]

    # Negating H1's conclusion forbids each possible red pair ending at 217.
    for step in range(1, 109):
        yield [-(1 + endpoint - 2 * step), -(1 + endpoint - step)]


def write_dimacs():
    formula = list(clauses())
    print(f"p cnf 217 {len(formula)}")
    for clause in formula:
        print(*clause, 0)


def inspect_lrat(path):
    data = path.read_bytes()
    counts = collections.Counter(added=0, literals=0, hint_integers=0,
                                 add_empty=0, rat=0, delete_actions=0, delete_ids=0)
    position = 0
    max_id = 0

    def integer():
        nonlocal position
        value = 0
        shift = 0
        while position < len(data):
            byte = data[position]
            position += 1
            value |= (byte & 127) << shift
            if byte < 128:
                return -(value // 2) if value % 2 else value // 2
            shift += 7
        raise ValueError("Incomplete LRAT integer")

    def sequence():
        values = []
        while (value := integer()) != 0:
            values.append(value)
        return values

    while position < len(data):
        action = chr(data[position])
        position += 1
        if action == "a":
            max_id = max(max_id, integer())
            clause = sequence()
            hints = sequence()
            counts["added"] += 1
            counts["literals"] += len(clause)
            counts["hint_integers"] += len(hints)
            counts["add_empty"] += int(not clause)
            counts["rat"] += int(any(h < 0 for h in hints))
        elif action == "d":
            counts["delete_actions"] += 1
            counts["delete_ids"] += len(sequence())
        else:
            raise ValueError(f"Unexpected LRAT action at offset {position - 1}")

    counts["max_certificate_id"] = max_id
    print(json.dumps({"sha256": hashlib.sha256(data).hexdigest(),
                      "size_bytes": len(data), "counts": counts}, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inspect-lrat", type=Path,
                        help="summarize binary LRAT actions instead of writing DIMACS to stdout")
    args = parser.parse_args()
    if args.inspect_lrat is None:
        write_dimacs()
    else:
        inspect_lrat(args.inspect_lrat)
