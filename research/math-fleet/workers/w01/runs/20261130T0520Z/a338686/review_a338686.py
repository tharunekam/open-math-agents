#!/usr/bin/env python3
"""Independent parsing and exact floor-arithmetic review of A338686 H1."""

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re


TARGET = "oeis-a338686.R1.H1"
PIN = "bd52a2fbaba43da1b990159816cfa1637ca36f15"
PROOF_SHA256 = "499b8cd61355648de1c2c0dca6cfd56294cecdba5aa6ba1481cf7655f0d9d613"
PROOF_BLOB = "28235733a303e2b2c1c92563b0fee613e6ce4416"
SOURCE_BLOBS = {
    "oeis-a338686.R1.lean": "54a2796d66575e4f0744bc6e41a3844321eb8850",
    "oeis-a338686.lean": "218856d4087550b5615b4f3b034e5e771f9966cd",
}


def identity(raw):
    return {
        "sha256": hashlib.sha256(raw).hexdigest(),
        "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest(),
        "bytes": len(raw),
    }


def without_comments(s):
    out, pos, depth = [], 0, 0
    while pos < len(s):
        if s.startswith("/-", pos):
            depth += 1
            out.append(" ")
            pos += 2
        elif depth and s.startswith("-/", pos):
            depth -= 1
            out.append(" ")
            pos += 2
        elif depth:
            out.append("\n" if s[pos] == "\n" else " ")
            pos += 1
        elif s.startswith("--", pos):
            end = s.find("\n", pos)
            if end == -1:
                break
            out.append("\n")
            pos = end + 1
        else:
            out.append(s[pos])
            pos += 1
    assert depth == 0, "Unclosed block comment"
    return "".join(out)


def compact(s):
    return re.sub(r"\s+", "", s)


def review(proof_path, source_dir, witness_path):
    raw = proof_path.read_bytes()
    proof_id = identity(raw)
    assert proof_id["sha256"] == PROOF_SHA256 and proof_id["git_blob"] == PROOF_BLOB
    source = without_comments(raw.decode("utf-8"))
    prefix = r"""\s*import\s+OMAReductions\.R_oeis_a338686_R1\s+
      set_option\s+maxRecDepth\s+4096\s+in\s+
      set_option\s+maxHeartbeats\s+2000000\s+in\s+
      theorem\s+OMA\.solution\s*:\s*OMA\.R_oeis_a338686_R1\.H1\s*:=\s*by\s+
      intro\s+n\s+hn\s+hpos\s+
      have\s+hlow\s*:\s*1\s*≤\s*n\s*:=\s*hpos\s+
      interval_cases\s+n\s*
    """
    branch = r"·\s+exact\s+⟨\s*([0-9]+)\s*,\s*([0-9]+)\s*,\s*([0-9]+)\s*,\s*by\s+norm_num\s*⟩\s*"
    matched = re.fullmatch(prefix + r"(?P<cases>(?:" + branch + r")+)", source, re.X)
    assert matched, "Executable source differs from the reviewed exact skeleton"
    tuples = [tuple(map(int, row)) for row in re.findall(branch, matched["cases"])]
    assert len(tuples) == 200

    sources, texts = {}, {}
    for name, expected_blob in SOURCE_BLOBS.items():
        data = (source_dir / name).read_bytes()
        sources[name] = identity(data)
        assert sources[name]["git_blob"] == expected_blob, name
        texts[name] = without_comments(data.decode("utf-8"))

    reduction = texts["oeis-a338686.R1.lean"]
    h1 = re.search(r"def\s+H1\s*:\s*Prop\s*:=\s*(.*?)\s*def\s+H2", reduction, re.S)
    exact_h1 = "∀ n : ℕ, n ≤ 200 → (0 < n → ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = n)"
    assert h1 and compact(h1[1]) == compact(exact_h1)
    assert "import OMAStatements.S_oeis_a338686" in reduction
    assert "namespace OMA.R_oeis_a338686_R1" in reduction
    parent = re.search(r"theorem\s+main\s*:\s*(.*?)\s*:=\s*by\s+sorry", texts["oeis-a338686.lean"], re.S)
    exact_parent = "∀ n : ℕ, 0 < n → ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = n"
    assert parent and compact(parent[1]) == compact(exact_parent)

    replay = []
    for n, (x, y, z) in enumerate(tuples, 1):
        assert all(type(t) is int and t >= 0 for t in (x, y, z)), n
        assert y >= 1 and z >= 2, n
        numerator = z * z
        quotient, remainder = divmod(numerator, 7)
        assert numerator == 7 * quotient + remainder and 0 <= remainder < 7, n
        rational = Fraction(numerator, 7)
        assert quotient <= rational < quotient + 1, n
        terms = [x**5, y*y, quotient]
        assert sum(terms) == n, (n, (x, y, z), terms)
        replay.append({"n": n, "witness": [x, y, z], "summands": terms, "sum": sum(terms), "division": {"numerator": numerator, "divisor": 7, "quotient": quotient, "remainder": remainder}, "y_lower_bound_satisfied": True, "z_lower_bound_satisfied": True})

    witness_raw = witness_path.read_bytes()
    auxiliary = json.loads(witness_raw)
    assert auxiliary["target"] == TARGET and auxiliary["base_commit"] == PIN
    assert len(auxiliary["witnesses"]) == 200
    for expected, observed in zip(replay, auxiliary["witnesses"]):
        assert observed["n"] == expected["n"]
        assert observed["witness"] == expected["witness"]
        assert observed["division"] == expected["division"]

    residues = dict(sorted(Counter(r["division"]["remainder"] for r in replay).items()))
    return {
        "schema_version": 1,
        "target_id": TARGET,
        "reviewer": "Independent mathematical source reviewer",
        "verdict": "pass_source_and_exact_arithmetic_review",
        "scope": "Existing finite H1 for positive n at most 200; H2 and the parent conjecture remain separate",
        "proof": {"path": "proofs/" + TARGET + ".lean", **proof_id},
        "source_pin": {"repository": "tharunekam/open-math-agents", "commit": PIN, "files": sources},
        "actual_lean_source_parsed": True,
        "entire_executable_source_matched": True,
        "author_generator_imported_or_executed": False,
        "exact_registered_type": "OMA.R_oeis_a338686_R1.H1",
        "cases": 200,
        "coordinates_checked": 600,
        "explicit_lower_bound_checks": 400,
        "range": {"minimum": 1, "maximum": 200, "n_zero": "Vacuous under 0 < n"},
        "witness_domain": {"x": "natural, so x ≥ 0", "y": "natural with y ≥ 1", "z": "natural with z ≥ 2"},
        "all_equations_hold": True,
        "division_semantics": "Nat division: floor(z²/7), checked by Euclidean quotient/remainder and exact rational inequalities",
        "all_euclidean_division_checks_pass": True,
        "all_exact_floor_inequality_checks_pass": True,
        "remainder_histogram": residues,
        "nonzero_remainder_cases": sum(v for r, v in residues.items() if r),
        "minimum_coordinates": [min(t[i] for t in tuples) for i in range(3)],
        "maximum_coordinates": [max(t[i] for t in tuples) for i in range(3)],
        "endpoints": [replay[0], replay[-1]],
        "auxiliary_witness_table_matches_actual_source_and_independent_division": True,
        "auxiliary_witness_table_identity": identity(witness_raw),
        "trust_review": {
            "introduced_axioms": 0,
            "admissions_in_candidate": 0,
            "native_decide": False,
            "extra_or_shadowing_declarations": False,
            "custom_metaprogramming": False,
            "parent_placeholder_used_as_a_proof": False,
            "static_dependency_analysis": "H1 unfolds to the displayed bounds and arithmetic proposition. Candidate uses only interval_cases, explicit triples and ordinary norm_num. Imported parent main is never referenced as evidence.",
            "actual_transitive_axiom_audit": "pending unchanged official checker",
            "lean_compilation": "not performed by this review"
        },
        "source_fidelity": {
            "primary_url": "https://oeis.org/A338686",
            "primary_retrieval": "Domain-restricted search returned OEIS entry and internal entry",
            "definition_matches": "Nonnegative x, y at least 1, z at least 2, fifth power plus square plus floor(z²/7)",
            "positive_index_conjecture_matches": True,
            "existing_empirical_range_reported_by_source": 2000000000,
            "new_numerical_verification_record_claimed": False,
            "new_mathematical_novelty_claimed": False
        },
        "finite_replay": replay,
        "required_before_acceptance": ["Pinned Lean compilation of these exact bytes", "Exact-target guard", "Actual transitive axiom audit", "Unchanged official checker acceptance", "Selected-repository publication and merge evidence"]
    }


def main():
    p = argparse.ArgumentParser()
    p.add_argument("proof", type=Path)
    p.add_argument("--sources", type=Path, default=Path(__file__).resolve().parent / "source")
    p.add_argument("--witnesses", type=Path, required=True)
    p.add_argument("--output", type=Path, default=Path(__file__).resolve().parent / "REVIEW.json")
    args = p.parse_args()
    result = review(args.proof, args.sources, args.witnesses)
    args.output.write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps({"verdict": result["verdict"], "proof": result["proof"], "cases": result["cases"], "lower_bound_checks": result["explicit_lower_bound_checks"], "remainder_histogram": result["remainder_histogram"], "maximum_coordinates": result["maximum_coordinates"], "endpoints": result["endpoints"], "review": identity(args.output.read_bytes())}, indent=2))


if __name__ == "__main__":
    main()
