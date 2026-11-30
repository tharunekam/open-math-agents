#!/usr/bin/env python3
"""Independent finite arithmetic and literal-source audit; this never runs Lean."""
import argparse
import hashlib
import json
import math
import re
from pathlib import Path

EXPECTED = {
    "proof": "0658e3a7c4bdbeaa1aa4c41e24a1d2b3ab7afd93c566edf2ae4f1fb4f6939f0e",
    "statement": "3eae71a7ae0aa5f37071c808376573c8ffb69f8b535aabdeb42cc9709bcf904d",
    "reduction": "9b8d6845fa21ade8bf583de05c0e53cf061d758cf6e82cb33bc0e9ab9da12987",
}


def fingerprint(path):
    raw = path.read_bytes()
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def prime(n):
    return n >= 2 and all(n % d for d in range(2, math.isqrt(n) + 1))


def divisors(n):
    if n == 0:
        return []
    pairs = {(d, n // d) for d in range(1, math.isqrt(n) + 1) if n % d == 0}
    return sorted({x for pair in pairs for x in pair})


def practical_by_subsets(n):
    if n <= 0:
        return False
    reachable = {0}
    for d in divisors(n):
        reachable |= {s + d for s in reachable}
    return set(range(1, n + 1)) <= reachable


def practical_by_interval_coverage(n):
    if n <= 0:
        return False
    covered = 0
    for d in range(1, n + 1):
        if n % d:
            continue
        if d > covered + 1:
            return False
        covered += d
        if covered >= n:
            return True
    return False


def canonical_tuples(n):
    roots = range(math.isqrt(n) + 1)
    primes = [k for k in roots if k == 0 or prime(2 * k + 1)]
    practical = [k for k in roots if k == 0 or practical_by_subsets(2 * k)]
    return {(x, y, u, v) for x in primes for y in primes
            for u in practical if u != 0 for v in practical
            if x**4 + 2*y*y + u*u + 3*v*v == n}


def primary_formula_tuples(n):
    # Independent enumeration in the original p,q coordinates. Solve the positive
    # u square from the remaining integer, instead of enumerating a fourth root.
    numbers = [1] + [p for p in range(3, 2 * math.isqrt(n) + 2, 2) if prime(p)]
    found = set()
    for p in numbers:
        for q in numbers:
            first = (p - 1)**4 // 16
            second = (q - 1)**2 // 2
            for v in range(math.isqrt(n) + 1):
                if v and not practical_by_interval_coverage(2 * v):
                    continue
                remainder = n - first - second - 3*v*v
                if remainder <= 0:
                    continue
                u = math.isqrt(remainder)
                if u*u == remainder and practical_by_interval_coverage(2 * u):
                    found.add(((p - 1)//2, (q - 1)//2, u, v))
    return found


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proof", type=Path, required=True)
    parser.add_argument("--statement", type=Path, required=True)
    parser.add_argument("--reduction", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    identities = {name: fingerprint(getattr(args, name)) for name in EXPECTED}
    for name in EXPECTED:
        assert identities[name]["sha256"] == EXPECTED[name], name + " identity changed"
    code = re.sub(r"/-.*?-/", "", args.proof.read_text(), flags=re.S)
    assert " ".join(code.split()) == (
        "import OMAReductions.R_oeis_a390799_R1 import Mathlib "
        "theorem OMA.solution : OMA.R_oeis_a390799_R1.H1 := by "
        "intro n hn hpos interval_cases n <;> decide +kernel")
    assert all(practical_by_subsets(m) == practical_by_interval_coverage(m)
               for m in range(1, 13))
    rows = []
    for n in range(1, 41):
        tuples = canonical_tuples(n)
        assert tuples == primary_formula_tuples(n)
        assert tuples, f"no representation for {n}"
        x, y, u, v = min(tuples)
        rows.append({"n": n, "count": len(tuples), "witness": {
            "x": x, "y": y, "p": 2*x+1, "q": 2*y+1, "u": u, "v": v}})
    assert canonical_tuples(0) == set()
    args.out.mkdir(parents=True, exist_ok=True)
    report = {
        "schema": "independent-a390799-literal-source-and-arithmetic-audit-v1",
        "decision": "PASS_SOURCE_AND_FINITE_MATHEMATICS_PENDING_LEAN",
        "target": "oeis-a390799.R1.H1", "source_identities": identities,
        "literal_proof_body_allowlist_passed": True,
        "forbidden_or_unreviewed_constructs_present": False,
        "exact_target": "OMA.R_oeis_a390799_R1.H1",
        "exact_final_declaration": "OMA.solution",
        "interval_cases_scope": {
            "domain": "Nat", "lower_assumption": "0 < n", "upper_assumption": "n <= 40",
            "inclusive_case_range": [1, 40], "closed_case_count": 40,
            "pinned_tactic_source": "https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Tactic/IntervalCases.lean",
            "static_reason": "The pinned tactic parses strict lower bounds and inclusive upper bounds; Bound.asLower turns the strict lower bound 0 into 1 and Bound.asUpper keeps the inclusive upper bound 40. It selects the strongest applicable bounds.",
            "unbounded_forall_decision_used": False,
            "zero_case": "Excluded by 0 < n; separately, the native count at 0 is zero."
        },
        "arithmetic_audit": {
            "two_independent_coordinate_enumerations_agree": True,
            "practical_subset_and_interval_coverage_checks_agree_through12": True,
            "all40_registered_positive_cases_have_explicit_witnesses": True,
            "minimum_count": min(r["count"] for r in rows),
            "maximum_count": max(r["count"] for r in rows), "cases": rows
        },
        "scope": "Existing finite H1 only; unrestricted H2 and parent are unresolved.",
        "proof_source_modified_by_reviewer": False, "lean_executed": False,
        "kernel_acceptance": False, "official_checker_acceptance": False,
        "normal_pr_acceptance": False, "remote_mutation_performed": False,
        "next_gate": "Check these exact bytes at the real clean candidate commit using the unchanged official checker, exact-target guard, and actual allowed-axiom audit."
    }
    path = args.out / "PROOF_REVIEW.json"
    path.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"review": str(path), "review_sha256": fingerprint(path)["sha256"],
                      "case_count": len(rows), "counts": [r["count"] for r in rows],
                      "proof_sha256": identities["proof"]["sha256"], "lean_executed": False}))


if __name__ == "__main__":
    main()
