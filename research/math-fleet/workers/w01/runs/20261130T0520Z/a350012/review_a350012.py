#!/usr/bin/env python3
"""Independent exact-source review; does not import or run the author's generator."""

import argparse
import hashlib
import json
from fractions import Fraction
from pathlib import Path
import re


TARGET = "oeis-a350012.R1.H1"
PIN = "bd52a2fbaba43da1b990159816cfa1637ca36f15"
EARLIER_PIN = "127ba4d24a4e46b35eb664a7ee10a3d6579cf554"
EXPECTED_PROOF_SHA256 = "90002f795d0a2740d3466c0b792f568350a00d061a20c5b6b7d8fa6d0846dca0"
EXPECTED_PROOF_BLOB = "aebaa7f2f530abd987f6960c64892757a44487ad"
SOURCE_BLOBS = {
    "oeis-a350012.R1.lean": "2b23eed404b0b044eb8a894913222234756aa213",
    "oeis-a350012.lean": "590d9b6a04b338a8ef7193478fedad1b17e6ee4c",
}


def identity(raw):
    return {
        "sha256": hashlib.sha256(raw).hexdigest(),
        "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest(),
        "bytes": len(raw),
    }


def without_comments(text):
    """Remove Lean comments with nested-block handling and preserve token boundaries."""
    output = []
    i = 0
    depth = 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            output.append(" ")
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            output.append(" ")
            i += 2
        elif depth:
            output.append("\n" if text[i] == "\n" else " ")
            i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            if end == -1:
                break
            output.append("\n")
            i = end + 1
        else:
            output.append(text[i])
            i += 1
    assert depth == 0, "Unclosed Lean block comment"
    return "".join(output)


def compact(text):
    return re.sub(r"\s+", "", text)


def review(proof_path, source_dir, witnesses_path):
    proof_raw = proof_path.read_bytes()
    proof_id = identity(proof_raw)
    assert proof_id["sha256"] == EXPECTED_PROOF_SHA256, "Candidate source hash changed"
    assert proof_id["git_blob"] == EXPECTED_PROOF_BLOB, "Candidate Git blob changed"
    proof = without_comments(proof_raw.decode("utf-8"))

    # Match the entire executable source, not selected lines or the auxiliary table.
    # This excludes extra declarations, shadowed names, hidden tactics, or trailing code.
    prefix = r"""\s*import\s+OMAReductions\.R_oeis_a350012_R1\s+
        set_option\s+maxRecDepth\s+4096\s+in\s+
        set_option\s+maxHeartbeats\s+2000000\s+in\s+
        theorem\s+OMA\.solution\s*:\s*OMA\.R_oeis_a350012_R1\.H1\s*:=\s*by\s+
        intro\s+n\s+hn\s+hpos\s+
        have\s+hlow\s*:\s*1\s*≤\s*n\s*:=\s*hpos\s+
        interval_cases\s+n\s*
    """
    branch = r"·\s+exact\s+⟨\s*([0-9]+)\s*,\s*([0-9]+)\s*,\s*([0-9]+)\s*,\s*([0-9]+)\s*,\s*by\s+norm_num\s*⟩\s*"
    match = re.fullmatch(prefix + r"(?P<branches>(?:" + branch + r")+)", proof, re.X)
    assert match, "Candidate is not exactly the reviewed proof skeleton"
    tuples = [tuple(map(int, row)) for row in re.findall(branch, match["branches"])]
    assert len(tuples) == 200, "Expected exactly the 200 cases n=1..200"

    sources = {}
    texts = {}
    for name, expected_blob in SOURCE_BLOBS.items():
        raw = (source_dir / name).read_bytes()
        sources[name] = identity(raw)
        assert sources[name]["git_blob"] == expected_blob, "Pinned source blob mismatch: " + name
        texts[name] = without_comments(raw.decode("utf-8"))

    reduction = texts["oeis-a350012.R1.lean"]
    h1 = re.search(r"def\s+H1\s*:\s*Prop\s*:=\s*(.*?)\s*def\s+H2", reduction, re.S)
    assert h1, "H1 definition missing"
    exact_h1 = "∀ n : ℕ, n ≤ 200 → (0 < n → ∃ x y z w : ℕ, 8 * x ^ 4 + 2 * y ^ 2 + z ^ 2 + 4 ^ w = 2 * n)"
    assert compact(h1[1]) == compact(exact_h1), "Registered H1 differs from reviewed statement"
    assert "import OMAStatements.S_oeis_a350012" in reduction
    assert "namespace OMA.R_oeis_a350012_R1" in reduction

    statement = texts["oeis-a350012.lean"]
    parent = re.search(r"theorem\s+main\s*:\s*(.*?)\s*:=\s*by\s+sorry", statement, re.S)
    assert parent, "Pinned parent statement missing"
    exact_parent = "∀ n : ℕ, 0 < n → ∃ x y z w : ℕ, 8 * x ^ 4 + 2 * y ^ 2 + z ^ 2 + 4 ^ w = 2 * n"
    assert compact(parent[1]) == compact(exact_parent), "Parent formula or domains differ"

    replay = []
    for n, (x, y, z, w) in enumerate(tuples, start=1):
        assert all(type(v) is int and v >= 0 for v in (x, y, z, w))
        terms = (8 * x**4, 2 * y**2, z**2, 4**w)
        assert sum(terms) == 2 * n, (n, (x, y, z, w), terms)
        numerator = z**2 + 4**w
        assert numerator % 2 == 0, ("Inexact quotient", n)
        exact_value = 4 * x**4 + y**2 + Fraction(numerator, 2)
        assert exact_value == n, ("Original rational expression", n, exact_value)
        replay.append({"n": n, "witness": [x, y, z, w], "doubled_terms": list(terms), "doubled_value": sum(terms), "exact_quotient": numerator // 2})

    witness_raw = witnesses_path.read_bytes()
    auxiliary = json.loads(witness_raw)
    assert auxiliary["target"] == TARGET and auxiliary["base"] == PIN
    assert [(r["n"], tuple(r["witness"])) for r in auxiliary["witnesses"]] == list(enumerate(tuples, 1)), "Auxiliary table differs from actual proof"

    return {
        "schema_version": 1,
        "target_id": TARGET,
        "reviewer": "Independent mathematical source reviewer",
        "verdict": "pass_source_and_exact_arithmetic_review",
        "scope": "Existing finite H1 for positive n at most 200; not H2 or the parent conjecture",
        "proof": {"path": "proofs/" + TARGET + ".lean", **proof_id},
        "source_pin": {"repository": "tharunekam/open-math-agents", "commit": PIN, "files": sources, "independently_fetched_identical_sources_at": [EARLIER_PIN, PIN]},
        "actual_lean_source_parsed": True,
        "entire_executable_source_matched": True,
        "author_generator_imported_or_executed": False,
        "exact_registered_type": "OMA.R_oeis_a350012_R1.H1",
        "cases": 200,
        "coordinates_checked": 800,
        "domain": "Natural numbers, including zero for each witness coordinate",
        "range": {"minimum": 1, "maximum": 200, "n_zero": "Vacuous because the target assumes 0 < n"},
        "all_doubled_equations_hold": True,
        "all_quotient_numerators_even": True,
        "all_original_rational_equations_hold": True,
        "auxiliary_witness_table_matches_actual_proof": True,
        "auxiliary_witness_table_identity": identity(witness_raw),
        "maximum_coordinates": [max(row[i] for row in tuples) for i in range(4)],
        "endpoints": [replay[0], replay[-1]],
        "trust_review": {
            "introduced_axioms": 0,
            "admissions_in_candidate": 0,
            "native_decide_in_candidate": False,
            "custom_metaprogramming_in_candidate": False,
            "extra_or_shadowing_declarations": False,
            "parent_placeholder_used_as_a_proof": False,
            "static_dependency_analysis": "H1 unfolds only to the displayed arithmetic proposition; candidate uses interval_cases and ordinary norm_num. Imported parent main contains the catalog placeholder but the candidate never references it.",
            "actual_transitive_axiom_audit": "pending unchanged official checker",
            "lean_compilation": "not performed by this review"
        },
        "source_fidelity": {
            "primary_url": "https://oeis.org/A350012",
            "primary_retrieval": "Domain-restricted search returned OEIS entry and internal entry; direct page open returned HTTP403",
            "definition_matches": "The primary entry uses nonnegative x,y,z,w and the exact expression 4*x^4+y^2+(z^2+4^w)/2",
            "positive_index_conjecture_matches": True,
            "existing_empirical_range_reported_by_source": 1000000,
            "new_numerical_record_claimed": False,
            "new_mathematical_novelty_claimed": False
        },
        "finite_replay": replay,
        "required_before_acceptance": ["Pinned Lean compilation of these exact bytes", "Exact-target guard", "Actual transitive axiom audit", "Unchanged official checker acceptance", "Selected-repository publication and merge evidence"]
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("proof", type=Path)
    parser.add_argument("--sources", type=Path, default=Path(__file__).resolve().parent / "source")
    parser.add_argument("--witnesses", type=Path, required=True)
    parser.add_argument("--output", type=Path, default=Path(__file__).resolve().parent / "REVIEW.json")
    args = parser.parse_args()
    report = review(args.proof, args.sources, args.witnesses)
    args.output.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps({"verdict": report["verdict"], "proof_sha256": report["proof"]["sha256"], "cases": report["cases"], "coordinates_checked": report["coordinates_checked"], "maximum_coordinates": report["maximum_coordinates"], "review": identity(args.output.read_bytes()), "endpoints": report["endpoints"]}, indent=2))


if __name__ == "__main__":
    main()
