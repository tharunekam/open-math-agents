"""Write the exact 218-position red-endpoint Green14 H1 clause set in DIMACS."""
import argparse
from pathlib import Path


def clauses():
    # Coordinate i on the extended board has DIMACS identifier i + 1.
    for point in (108, 112, 217):
        yield (point + 1,)
    for point in (109, 110, 111):
        yield (-(point + 1),)
    for length, sign in ((3, -1), (15, 1)):
        for step in range(1, 217 // (length - 1) + 1):
            for start in range(218 - (length - 1) * step):
                yield tuple(sign * (start + i * step + 1) for i in range(length))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    output = parser.parse_args().output
    rows = list(clauses())
    assert len(rows) == len(set(rows))
    assert all(1 <= abs(lit) <= 218 for row in rows for lit in row)
    text = f"p cnf 218 {len(rows)}\n"
    text += "".join(" ".join(map(str, row)) + " 0\n" for row in rows)
    output.write_bytes(text.encode("ascii"))


if __name__ == "__main__":
    main()
