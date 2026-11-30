#!/usr/bin/env python3
"""Independent source and exact arithmetic review of the positive factorial-pair step."""

import argparse
import hashlib
import json
from math import factorial
from pathlib import Path
import re


TARGET = "oeis-a108069.R1.H1"
PIN = "bd52a2fbaba43da1b990159816cfa1637ca36f15"
PROOF_SHA256 = "b355b5905abe4b964c77ad3869023e70fffa835ec2c1bbe5fba10bd7ded9a615"
PROOF_BLOB = "d43219a816cefcb997ba17d0c4404a60e54f9c88"
SOURCE_BLOBS = {
    "oeis-a108069.R1.lean": "bca197938ab8d8e64a3512c2203e583305d68fd8",
    "oeis-a108069.lean": "ab72b74896e30fac993148732d871c82d70030b4",
    "accepted-oeis-a108068.R1.H1.lean": "c60ddfc64baff71f1bec23b2be7805d1c7f6e5a4",
}


def identity(raw):
    return {
        "sha256": hashlib.sha256(raw).hexdigest(),
        "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest(),
        "bytes": len(raw),
    }


def without_comments(text):
    out = []
    i = 0
    depth = 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            out.append(" ")
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            out.append(" ")
            i += 2
        elif depth:
            out.append("\n" if text[i] == "\n" else " ")
            i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            if end == -1:
                break
            out.append("\n")
            i = end + 1
        else:
            out.append(text[i])
            i += 1
    assert depth == 0
    return "".join(out)


def compact(s):
    return re.sub(r"\s+", "", s)


def segment(source, start, end):
    assert source.count(start) == 1
    assert source.count(end) == 1
    return source.split(start, 1)[1].split(end, 1)[0]


def review(proof_path, sources_path):
    raw = proof_path.read_bytes()
    proof_id = identity(raw)
    assert proof_id["sha256"] == PROOF_SHA256
    assert proof_id["git_blob"] == PROOF_BLOB
    source = without_comments(raw.decode("utf-8"))

    sources = {}
    texts = {}
    for name, blob in SOURCE_BLOBS.items():
        data = (sources_path / name).read_bytes()
        sources[name] = identity(data)
        assert sources[name]["git_blob"] == blob, name
        texts[name] = without_comments(data.decode("utf-8"))

    assert re.findall(r"(?m)^\s*import\s+(\S+)\s*$", source) == ["OMAReductions.R_oeis_a108069_R1"]
    declarations = re.findall(r"(?m)^\s*(?:lemma|theorem|def|axiom|opaque|abbrev)\s+(\S+)", source)
    assert declarations == ["factorial_ge_5040", "index_lt_seven", "filter_eq", "OMA.solution"]
    assert not re.search(r"\b(?:sorry|admit|axiom|native_decide|unsafe|partial|run_tac|local|instance|macro|elab)\b|#(?:eval|reduce)", source)
    assert "OMA.S_oeis_a108069.main" not in source
    assert "OMA.R_oeis_a108069_R1.main" not in source

    reduction = texts["oeis-a108069.R1.lean"]
    assert compact(segment(reduction, "def H1 : Prop :=", "def H2 : Prop :=")) == "4∈Set.rangea"
    assert "open OMA.S_oeis_a108069" in reduction
    statement = texts["oeis-a108069.lean"]
    expected_a = "((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p => Nat.factorial p.1 * Nat.factorial p.2 = n)).card"
    assert compact(segment(statement, "def a (n : ℕ) : ℕ :=", "theorem main :")) == compact(expected_a)

    previous = texts["accepted-oeis-a108068.R1.H1.lean"]
    for start, end in [("lemma factorial_ge_5040", "lemma index_lt_seven"), ("lemma index_lt_seven", "lemma filter_eq")]:
        assert compact(segment(source, start, end)) == compact(segment(previous, start, end))

    filter_type = segment(source, "lemma filter_eq :", "end A108069Certificate").split(":= by", 1)[0]
    expected_filter_type = "((Finset.Icc 1 720 ×ˢ Finset.Icc 1 720).filter (fun p => Nat.factorial p.1 * Nat.factorial p.2 = 720)) = ((Finset.Icc 1 6 ×ˢ Finset.Icc 1 6).filter (fun p => Nat.factorial p.1 * Nat.factorial p.2 = 720))"
    assert compact(filter_type) == compact(expected_filter_type)
    expected_final = "theorem OMA.solution : OMA.R_oeis_a108069_R1.H1 := by refine ⟨720, ?_⟩ change ((Finset.Icc 1 720 ×ˢ Finset.Icc 1 720).filter (fun p => Nat.factorial p.1 * Nat.factorial p.2 = 720)).card = 4 rw [A108069Certificate.filter_eq] decide +kernel"
    final = "theorem OMA.solution" + source.split("theorem OMA.solution", 1)[1]
    assert compact(final) == compact(expected_final)

    # Exact independent enumeration of the reduced positive domain, not 720^2 pairs.
    facts = {i: factorial(i) for i in range(1, 8)}
    assert facts[7] == 5040 and facts[7] > 720
    cases = [{"i": i, "j": j, "factorial_i": facts[i], "factorial_j": facts[j], "product": facts[i] * facts[j], "matches_720": facts[i] * facts[j] == 720} for i in range(1, 7) for j in range(1, 7)]
    assert len(cases) == 36
    pairs = [(c["i"], c["j"]) for c in cases if c["matches_720"]]
    assert pairs == [(1, 6), (3, 5), (5, 3), (6, 1)]
    assert len(set(pairs)) == 4
    assert all((j, i) in pairs for i, j in pairs)
    zero_allowed = [(i, j) for i in range(7) for j in range(7) if factorial(i) * factorial(j) == 720]
    assert [p for p in zero_allowed if 0 in p] == [(0, 6), (6, 0)]
    assert set(zero_allowed) - {(0, 6), (6, 0)} == set(pairs)

    return {
        "schema_version": 1,
        "target_id": TARGET,
        "reviewer": "Independent mathematical source reviewer",
        "verdict": "pass_source_and_exact_arithmetic_review",
        "proof": {"path": "proofs/" + TARGET + ".lean", **proof_id},
        "source_pin": {"repository": "tharunekam/open-math-agents", "commit": PIN, "files": sources},
        "exact_target": "4 ∈ Set.range OMA.S_oeis_a108069.a",
        "witness_n": 720,
        "domain": "Ordered pairs of positive natural indices; both lower bounds are 1",
        "cutoff": {
            "universal_statement": "For every natural i with 7 ≤ i, 5040 ≤ i!",
            "independent_argument": "The zero case is impossible. In a successor case with predecessor at least 7, (i+1)! = i*i! + i! ≥ i! ≥ 5040; otherwise the predecessor is exactly 6 and 7! = 5040.",
            "other_factor_positivity": "For any natural j, 1 ≤ j!, including j=0; therefore i! ≤ i!*j! = 720",
            "contradiction": "i≥7 would imply 5040≤720; hence i<7",
            "symmetry": "Apply the same lemma to j!*i!=720, justified by multiplication commutativity",
            "unbounded_proof_reviewed": True,
            "finite_samples_used_as_universal_proof": False,
            "two_helper_bodies_identical_to_existing_A108068_source": True
        },
        "filter_equality": {
            "original_bounds": [1, 720],
            "reduced_bounds": [1, 6],
            "forward": "Retain both original lower bounds and the product equality; i<7 and j<7 give both upper bounds 6",
            "reverse": "Retain both lower bounds and product equality; upper bounds 6 imply upper bounds 720",
            "zero_indices_excluded_in_both_directions": True,
            "condition_preserved_without_weakening": True
        },
        "factorials_one_through_seven": facts,
        "reduced_pairs_checked": 36,
        "exact_count_at_720": 4,
        "matching_ordered_pairs": pairs,
        "excluded_zero_index_pairs": [(0, 6), (6, 0)],
        "all_reduced_cases": cases,
        "trust_review": {
            "candidate_hash_and_source_blobs_match": True,
            "exact_import_and_final_theorem_type": True,
            "extra_axioms_or_admissions": False,
            "native_decide": False,
            "final_decision_method": "decide +kernel on the 36-pair finite domain",
            "parent_placeholder_used_as_evidence": False,
            "candidate_has_no_reference_to_parent_main": True,
            "actual_transitive_axiom_audit": "pending unchanged official checker",
            "lean_compilation": "not performed by this review"
        },
        "source_fidelity": {
            "primary_url": "https://oeis.org/A108069",
            "primary_retrieval": "Domain-restricted primary-source search",
            "definition": "Ordered pairs (i,j) with i≥1, j≥1, and i!*j!=n",
            "positive_index_convention_matches": True,
            "scope": "Attainment of four at 720, not the universal upper bound or parent maximum conjecture"
        },
        "attribution": "Candidate explicitly credits adaptation of the existing selected-repository A108068 cutoff argument at the same source pin",
        "required_before_acceptance": ["Pinned Lean compilation of these exact bytes", "Exact-target guard", "Actual transitive axiom audit", "Unchanged official checker acceptance", "Selected-repository publication and merge evidence"]
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("proof", type=Path)
    parser.add_argument("--sources", type=Path, default=Path(__file__).resolve().parent / "source")
    parser.add_argument("--output", type=Path, default=Path(__file__).resolve().parent / "REVIEW.json")
    args = parser.parse_args()
    report = review(args.proof, args.sources)
    args.output.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps({"verdict": report["verdict"], "proof": report["proof"], "pairs_checked": report["reduced_pairs_checked"], "winning_pairs": report["matching_ordered_pairs"], "review": identity(args.output.read_bytes())}, indent=2))


if __name__ == "__main__":
    main()
