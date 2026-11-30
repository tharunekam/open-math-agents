#!/usr/bin/env python3
"""Independent exact-byte and arithmetic audit; does not invoke Lean."""
from pathlib import Path
from math import isqrt
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent
FINITE = ROOT.parent
ORIGINAL = ROOT / "original-rejected.lean"
REPAIRED = FINITE / "oeis-a387940.R1.H1.lean"
OLD_SHA = "1650e9ca73822282b2dde5ec5428e9ad7aee28a52f4abfb814a5d53020b037fa"
NEW_SHA = "f0f1d74bd6ecb8f352fc8962c57ef871d36dd6e95881cc6230d73f76afb60bed"
TERM = r"by exact Nat\.Prime\.mul_isAlmostPrime_two \(p := (\d+)\) \(q := (\d+)\) \(by decide \+kernel\) \(by decide \+kernel\)"
NEW_CASE = re.compile(r"  · exact ⟨(\d+), by decide \+kernel, " + TERM + r", (\d+), by norm_num⟩")
OLD_CASE = re.compile(r"  · exact ⟨(\d+), by decide \+kernel, by decide \+kernel, (\d+), by norm_num⟩")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def main():
    old_bytes, new_bytes = ORIGINAL.read_bytes(), REPAIRED.read_bytes()
    assert sha(old_bytes) == OLD_SHA and sha(new_bytes) == NEW_SHA and len(new_bytes) == 48482
    old, new = old_bytes.decode(), new_bytes.decode()
    old_header, old_body = old.split("  interval_cases n\n", 1)
    new_header, new_body = new.split("  interval_cases n\n", 1)
    assert old_header == new_header
    assert old_header.startswith("import OMAReductions.R_oeis_a387940_R1\n")
    assert "theorem OMA.solution : OMA.R_oeis_a387940_R1.H1 := by\n  intro n hn hpos\n" in old_header
    assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", new)
    old_lines, new_lines = old_body.splitlines(), new_body.splitlines()
    assert len(old_lines) == len(new_lines) == 300
    assert re.sub(TERM, "by decide +kernel", new) == old
    cases = []
    for n, (old_line, new_line) in enumerate(zip(old_lines, new_lines, strict=True), 1):
        old_match, new_match = OLD_CASE.fullmatch(old_line), NEW_CASE.fullmatch(new_line)
        assert old_match and new_match, (n, "unexpected proof syntax")
        k, p, q, m = map(int, new_match.groups())
        assert (k, m) == tuple(map(int, old_match.groups())), (n, "changed witness")
        assert prime(p) and prime(q) and p != q, (n, "invalid distinct primes")
        assert p * q == k, (n, "literal product mismatch")
        assert all(k % (d*d) for d in range(2, isqrt(k) + 1)), (n, "not squarefree")
        assert n*n + k == m*m, (n, "incorrect square witness")
        cases.append({"n": n, "k": k, "p": p, "q": q, "m": m})
    # Independently retrieved primary source is bound to the pinned Mathlib.
    primary = (ROOT / "AlmostPrime.lean").read_bytes()
    binding = json.loads((ROOT / "source-binding.json").read_text())
    assert sha(primary) == binding["sha256"] == "f06b49c6326bb45f84ed1b00f3591c0300c6837eecfc918b9495278a918f7249"
    assert hashlib.sha1(b"blob " + str(len(primary)).encode() + b"\0" + primary).hexdigest() == binding["git_blob"] == "0d6e654eed48fb6481c4d60de1fa5c09bd4fea26"
    primary = primary.decode()
    assert "abbrev IsSemiprime (n : ℕ) : Prop :=\n  IsAlmostPrime 2 n" in primary
    assert "theorem Prime.mul_isAlmostPrime_two (hp : p.Prime) (hq : q.Prime) :\n    IsAlmostPrime 2 (p * q) := by\n  simpa using hp.isAlmostPrime_one.mul hq.isAlmostPrime_one" in primary
    reduction = (ROOT / "reduction.lean").read_text()
    expected_h1 = "∀ n : ℕ, n ≤ 300 → (1 ≤ n → ∃ k : ℕ, Squarefree k ∧ k.IsSemiprime ∧ IsSquare (n ^ 2 + k))"
    h1 = re.search(r"def H1 : Prop :=\n(.*?)(?=\n\n)", reduction, re.S)[1]
    assert " ".join(h1.split()) == expected_h1
    verdict = json.loads((ROOT / "original-verdict.json").read_text())
    assert verdict["verdict"] == "rejected" and verdict["reason"] == "does not compile"
    assert "Decidable (Nat.IsSemiprime" in verdict["log"]
    a276825 = FINITE / "oeis-a276825.R1.H1.lean"
    accepted = json.loads((ROOT / "accepted-a276825-verdict.json").read_text())
    assert accepted["verdict"] == "accepted" and accepted["target"] == "OMA.R_oeis_a276825_R1.H1" and accepted["errors"] == []
    assert sha(a276825.read_bytes()) == "ceed66c316ecdde85c3bee7f6c17236c50c9d8da95a5d2cce80dd411cb2c9541"
    report = {
        "schema": "independent-a387940-semiprime-repair-review-v1",
        "decision": "PASS_SOURCE_AND_ALL_300_WITNESSES_FOR_HOSTED_RECHECK",
        "exact_target": "OMA.R_oeis_a387940_R1.H1",
        "original_rejected_run": 46373481396,
        "original_rejected_head": "29295efc39dfda3a54f5508f48629fef2c1f7b51",
        "original_sha256": OLD_SHA,
        "repaired_sha256": NEW_SHA,
        "repaired_bytes": len(new_bytes),
        "independently_checked_cases": 300,
        "range": {"first": 1, "last": 300, "inclusive": True},
        "all_original_k_and_m_witnesses_unchanged": True,
        "all_distinct_prime_pairs_trial_division_checked": True,
        "all_product_equalities_checked": True,
        "all_squarefree_properties_independently_checked": True,
        "all_n_squared_plus_k_equals_m_squared_checked": True,
        "only_semiprime_fields_changed": True,
        "unchanged_header_import_target_options_domain_squarefree_and_square_fields": True,
        "exact_repair_count": 300,
        "first_case": cases[0], "last_case": cases[-1],
        "max_prime": max(max(c["p"], c["q"]) for c in cases),
        "max_k": max(c["k"] for c in cases),
        "pinned_primary_source": binding,
        "lemma_semantics": "Nat.Prime.mul_isAlmostPrime_two takes the two actual prime proofs and proves IsAlmostPrime 2 (p*q). IsSemiprime is its definitional abbreviation; all literal p*q products equal the unchanged k. The separate Squarefree field still excludes repeated prime factors.",
        "boundary_scope": "n=0 is vacuous because H1 includes 1 <= n. The introduced lower and upper bounds give exactly 1 through 300 to interval_cases. No existence for n>300 and no minimality of k is claimed.",
        "a276825_unchanged_sha256": sha(a276825.read_bytes()),
        "lean_compilation_performed_by_this_review": False,
        "repaired_source_kernel_accepted": False,
        "normal_pr_acceptance": False,
        "parent_proved": False,
        "next_gate": "Run the unchanged official checker on exactly the repaired SHA256. The original rejection remains a rejection; this source/arithmetic review does not supersede a kernel verdict.",
        "remote_mutations": False
    }
    (ROOT / "REVIEW.json").write_text(json.dumps(report, indent=2) + "\n")
    (ROOT / "case_checks.json").write_text(json.dumps(cases, indent=2) + "\n")
    print(json.dumps({key: report[key] for key in ["decision", "repaired_sha256", "repaired_bytes", "independently_checked_cases", "first_case", "last_case", "max_prime", "max_k", "a276825_unchanged_sha256"]}, indent=2))
    print("review_sha256=" + sha((ROOT / "REVIEW.json").read_bytes()))


if __name__ == "__main__":
    main()
