"""Check a refutation encoded as unit-clause IDs and exhaustive binary splits."""
import argparse
import gzip
import hashlib
import json


def coloring_formula():
    size = 218
    clauses = []
    # A progression is determined by its two first points, a < b.
    for length, sign in ((3, -1), (15, 1)):
        for a in range(size):
            for b in range(a + 1, size):
                last = a + (length - 1) * (b - a)
                if last < size:
                    clauses.append(tuple(sign * (j + 1) for j in range(a, last + 1, b - a)))
    for p, is_red in ((74, True), (83, True), (108, True), (112, True), (217, True),
                      (109, False), (110, False), (111, False)):
        clauses.append(((p + 1) if is_red else -(p + 1),))
    return clauses


def verify(path):
    clauses = coloring_formula()
    stats = dict(units=0, splits=0, contradictions=0, max_depth=0)
    digest = hashlib.sha256()
    def visit(lines, value, depth):
        stats["max_depth"] = max(stats["max_depth"],depth)
        for line in lines:
            digest.update(line)
            op,number = line.split()
            i = int(number)
            if op == b"s":
                if not (1 <= i <= 218 and value[i] == 0):
                    raise ValueError("invalid or already assigned split variable")
                stats["splits"] += 1
                for polarity in (1, -1):
                    branch = value.copy()
                    branch[i] = polarity
                    visit(lines, branch, depth + 1)
                return
            if not (0 <= i < len(clauses)):
                raise ValueError("out-of-range clause identifier")
            unit = None
            for lit in clauses[i]:
                v = value[abs(lit)]
                if v == (1 if lit > 0 else -1):
                    raise ValueError("satisfied clause used as a reason")
                if v == 0:
                    if unit is not None:
                        raise ValueError("reason has multiple open literals")
                    unit = lit
            if op == b"u" and unit is not None:
                value[abs(unit)] = 1 if unit > 0 else -1
                stats["units"] += 1
            elif op == b"c" and unit is None:
                stats["contradictions"] += 1
                return
            else:
                raise ValueError("invalid leaf or unit propagator")
        raise ValueError("unfinished refutation")
    open_trace = gzip.open if path.endswith(".gz") else open
    with open_trace(path,"rb") as lines:
        visit(lines,[0]*219,0)
        if lines.read(1):
            raise ValueError("trailing input after the proof tree")
    if stats["contradictions"] != stats["splits"]+1:
        raise ValueError("missing branch")
    return dict(clauses=len(clauses),verified_unsat=True,trace_sha256=digest.hexdigest(),**stats)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("trace")
    print(json.dumps(verify(parser.parse_args().trace),indent=2))
