"""Independently audit the literal Lean case rows, using a sieve-based factorization."""
import argparse
import collections
import datetime
import hashlib
import json
import math
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
EXPECTED = {
    "oeis-a276825.R1.H1": "ceed66c316ecdde85c3bee7f6c17236c50c9d8da95a5d2cce80dd411cb2c9541",
    "oeis-a387940.R1.H1": "1650e9ca73822282b2dde5ec5428e9ad7aee28a52f4abfb814a5d53020b037fa",
}


def fingerprint(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def primes_up_to(bound):
    sieve = bytearray(b"\x01") * (bound + 1)
    sieve[0:2] = b"\x00\x00"
    for p in range(2, math.isqrt(bound) + 1):
        if sieve[p]:
            sieve[p * p:bound + 1:p] = b"\x00" * ((bound - p * p) // p + 1)
    return [p for p in range(2, bound + 1) if sieve[p]]


def factor_with_sieve(value, primes):
    remaining, factors = value, []
    for p in primes:
        if p * p > remaining:
            break
        while remaining % p == 0:
            factors.append(p)
            remaining //= p
    if remaining > 1:
        factors.append(remaining)
    assert math.prod(factors) == value
    return factors


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proof-dir", required=True, type=Path)
    args = parser.parse_args()
    primes = primes_up_to(20000)
    reports = {}
    for target, expected_sha in EXPECTED.items():
        proof = args.proof_dir / (target + ".lean")
        raw = proof.read_bytes()
        assert fingerprint(raw)["sha256"] == expected_sha
        text = raw.decode()
        body = re.sub(r"/-.*?-/", "", text, flags=re.S)
        assert not re.search(r"\b(?:axiom|sorry|admit|native_decide|unsafe)\b|Lean\.ofReduceBool|#", body)
        name = target.split(".")[0]
        ns = "OMA.R_" + name.replace("-", "_") + "_R1"
        expected_header = (
            f"import OMAReductions.R_{name.replace('-', '_')}_R1\n\n"
            "set_option maxRecDepth 4096 in\nset_option maxHeartbeats 2000000 in\n"
            f"theorem OMA.solution : {ns}.H1 := by\n  intro n hn hpos\n"
            + ("  have hlow : 2 ≤ n := hpos\n" if name == "oeis-a276825" else "")
            + "  interval_cases n\n"
        )
        normalized = re.sub(r"\n{3,}", "\n\n", body)
        assert normalized.startswith(expected_header)
        cases = normalized[len(expected_header):].splitlines()
        reduction_bytes = (ROOT / name / "reduction.lean").read_bytes()
        statement_bytes = (ROOT / name / "statement.lean").read_bytes()
        if name == "oeis-a276825":
            assert len(cases) == 299
            assert "∀ n : ℕ, n ≤ 300 →" in reduction_bytes.decode()
            assert "1 < n → ∃ x P : ℕ, 0 < x ∧ 0 < P ∧ P.primeFactorsList.length ≤ 2 ∧ x ^ 3 + P = n" in reduction_bytes.decode()
            rows, histogram, empty = [], collections.Counter(), []
            for n, case in enumerate(cases, 2):
                match = re.fullmatch(r"  · exact ⟨(\d+), (\d+), by decide \+kernel⟩", case)
                assert match, case
                x, remainder = map(int, match.groups())
                factors = factor_with_sieve(remainder, primes)
                assert x > 0 and remainder > 0 and len(factors) <= 2
                assert x ** 3 + remainder == n
                histogram[len(factors)] += 1
                if remainder == 1:
                    empty.append(n)
                rows.append({"n": n, "x": x, "P": remainder, "prime_factors": factors})
            actual = {"case_count": len(rows), "case_domain": [2, 300], "all_equations_true": True,
                      "all_positive_constraints_true": True, "prime_factor_multiplicity_histogram": dict(histogram),
                      "empty_product_cases": empty,
                      "boundary_reason": "n=0 and n=1 have false premise 1<n. hpos is definitionally 2<=n and supplies the lower bound for interval_cases."}
        else:
            assert len(cases) == 300
            assert "∀ n : ℕ, n ≤ 300 →" in reduction_bytes.decode()
            assert "Squarefree k ∧ k.IsSemiprime ∧ IsSquare (n ^ 2 + k)" in reduction_bytes.decode()
            rows = []
            for n, case in enumerate(cases, 1):
                match = re.fullmatch(r"  · exact ⟨(\d+), by decide \+kernel, by decide \+kernel, (\d+), by norm_num⟩", case)
                assert match, case
                k, m = map(int, match.groups())
                factors = factor_with_sieve(k, primes)
                assert len(factors) == 2 and len(set(factors)) == 2
                assert all(p in primes for p in factors)
                assert n * n + k == m * m
                assert factors[1] - factors[0] == 2 * n
                rows.append({"n": n, "k": k, "m": m, "prime_factors": factors})
            actual = {"case_count": len(rows), "case_domain": [1, 300], "all_square_equations_true": True,
                      "all_exactly_two_prime_factors": True, "all_prime_factors_distinct": True,
                      "max_k": max(row["k"] for row in rows), "max_square_root": max(row["m"] for row in rows),
                      "boundary_reason": "n=0 has false premise 1<=n. Every remaining n through300 appears exactly once.",
                      "constructor_review": "The flattened constructor provides k, Squarefree k, Nat.IsSemiprime k, and an explicit natural square root m; the final numeric equality is discharged with norm_num."}
        row_bytes = (json.dumps(rows, sort_keys=True, separators=(",", ":")) + "\n").encode()
        reports[target] = {"source": fingerprint(raw), "reduction": fingerprint(reduction_bytes),
                           "statement": fingerprint(statement_bytes), "literal_case_audit": actual,
                           "literal_rows_sha256": hashlib.sha256(row_bytes).hexdigest(),
                           "first_import_exact_canonical_reduction": True, "final_type_exact_registered_H1": True,
                           "only_scoped_allowed_numeric_options": {"maxRecDepth": 4096, "maxHeartbeats": 2000000},
                           "no_admissions_native_decision_or_additional_declarations": True,
                           "source_review_verdict": "pass", "kernel_checked": False, "official_acceptance": False}
    result = {"schema": "independent-literal-finite-h1-proof-source-review-v1", "reviewer": "/root/repo_triage",
              "observed_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
              "base_main": "8f25765fb90e6a449159638d3082a1cd62b03583",
              "review_method": "Read and strictly parsed every literal Lean proof case directly, without using witness JSON as the input; recomputed factorization using a separate prime-sieve algorithm and checked all natural integer equations.",
              "proofs": reports, "actual_compiler_verification_required": True,
              "ownership": "Live w07 generation5 is held by another run; this is complementary local review without a worker/target claim or PR.",
              "scope": "Only the existing registered finite H1 statements are represented. Unbounded H2 and parent conjectures remain open. No new empirical record is claimed."}
    output = ROOT / "PROOF_SOURCE_REVIEW.json"
    output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"path": str(output), "sha256": fingerprint(output.read_bytes())["sha256"],
                      "verdict": "pass", "literal_cases": 599, "proofs": {k: v["source"] for k, v in reports.items()}}))


if __name__ == "__main__":
    main()
