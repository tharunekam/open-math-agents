#!/usr/bin/env python3
"""Recompute every witness in the exact committed proof of PR21.

Run:
    python3 audit.py
The script checks source identity, exact theorem shape and all 200 equations.
It does not execute Lean or assert an official checker verdict.
"""
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re

BASE = Path(__file__).resolve().parent
manifest = json.loads((BASE / "source_manifest.json").read_text())

def git_blob_sha(data):
    header = b"blob " + str(len(data)).encode("ascii") + b"\0"
    return hashlib.sha1(header + data).hexdigest()

source = {}
identities = {}
for kind, entry in manifest["files"].items():
    data = (BASE / entry["local_file"]).read_bytes()
    assert git_blob_sha(data) == entry["git_blob_sha"], (kind, "Git blob mismatch")
    source[kind] = data.decode("utf-8")
    identities[kind] = {
        "bytes": len(data),
        "git_blob_sha1": git_blob_sha(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "url": entry["url"],
    }

assert manifest["head_sha"] == "2573db6932143d4fdac2d5c8a61917ffadff5cdb"
assert manifest["pr_metadata"]["head_sha"] == manifest["head_sha"]
assert manifest["pr_metadata"]["base"] == "main"
assert manifest["pr_metadata"]["changed_files"] == ["proofs/oeis-a350012.R1.H1.lean"]
assert manifest["pr_metadata"]["deletions"] == 0
assert identities["reduction"]["git_blob_sha1"] == "2b23eed404b0b044eb8a894913222234756aa213"
assert identities["statement"]["git_blob_sha1"] == "590d9b6a04b338a8ef7193478fedad1b17e6ee4c"

proof = source["proof"]
assert proof.count("/-") == 1 and proof.count("-/") == 1
code = re.sub(r"/-[\s\S]*?-/", "", proof)
prefix = (
    "import OMAReductions.R_oeis_a350012_R1\n\n\n\n"
    "set_option maxRecDepth 4096 in\n"
    "set_option maxHeartbeats 2000000 in\n"
    "theorem OMA.solution : OMA.R_oeis_a350012_R1.H1 := by\n"
    "  intro n hn hpos\n"
    "  have hlow : 1 ≤ n := hpos\n"
    "  interval_cases n\n"
)
assert code.startswith(prefix), "Unexpected theorem header, commands, imports, or tactics"
witness_text = code[len(prefix):]
line_pattern = re.compile(
    r"  · exact ⟨([0-9]+), ([0-9]+), ([0-9]+), ([0-9]+), by norm_num⟩"
)
lines = witness_text.splitlines()
assert len(lines) == 200, ("Witness line count", len(lines))
assert witness_text.endswith("\n")
checked = []
for n, line in enumerate(lines, start=1):
    match = line_pattern.fullmatch(line)
    assert match is not None, ("Unexpected source", n, line)
    x, y, z, w = map(int, match.groups())
    assert min(x, y, z, w) >= 0
    terms = [8 * x**4, 2 * y**2, z**2, 4**w]
    assert sum(terms) == 2 * n, (n, [x,y,z,w], terms)
    assert (z**2 + 4**w) % 2 == 0, ("Parity", n)
    rational = 4 * x**4 + y**2 + Fraction(z**2 + 4**w, 2)
    assert rational == n, ("Original rational equation", n)
    checked.append({
        "n": n, "witness": [x,y,z,w], "doubled_equation_terms": terms,
        "doubled_equation_rhs": 2*n,
        "original_exact_rational_value": int(rational)
    })

# Bind the H1 reference to the existing, unmodified finite statement.
h1 = (
    "def H1 : Prop :=\n"
    "  ∀ n : ℕ, n ≤ 200 →\n"
    "    (0 < n →\n"
    "    ∃ x y z w : ℕ, 8 * x ^ 4 + 2 * y ^ 2 + z ^ 2 + 4 ^ w = 2 * n)"
)
assert h1 in source["reduction"]
assert "def H2 : Prop :=\n  ∀ n : ℕ, 200 < n →" in source["reduction"]
assert (
    "∀ n : ℕ, 0 < n →\n"
    "      ∃ x y z w : ℕ, 8 * x ^ 4 + 2 * y ^ 2 + z ^ 2 + 4 ^ w = 2 * n"
) in source["statement"]
for marker in (
    "sorry", "admit", "axiom", "native_decide", "unsafe", "partial",
    "implemented_by", "extern", "macro", "syntax", "elab", "notation",
    "initialize", "run_cmd", "attribute", "opaque", "sorryAx", "ofReduceBool"
):
    assert not re.search(r"\b" + re.escape(marker) + r"\b", code), marker
assert "#" not in code and '"' not in code
assert "OMA.S_oeis_a350012.main" not in code
assert len(re.findall(r"\btheorem\b", code)) == 1

# H1's antecedent is n<=200 followed by 0<n. Thus 1..200 is the entire
# nonvacuous domain; n=0 has the false antecedent 0<0.
assert not (0 < 0)
assert [row["n"] for row in checked] == list(range(1, 201))
assert len({row["n"] for row in checked}) == 200

report = {
    "schema_version": 1,
    "verdict": "PASS_INDEPENDENT_SOURCE_AND_ARITHMETIC_AUDIT",
    "stage": "research",
    "repository": manifest["repository"],
    "pr_number": 21,
    "pr_url": manifest["pr_url"],
    "immutable_head": manifest["head_sha"],
    "exact_target": "OMA.R_oeis_a350012_R1.H1",
    "source_identities": identities,
    "audit_script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    "changed_files": manifest["pr_metadata"]["changed_files"],
    "checks": {
        "exact_source_blob_identity": True,
        "pr_head_matches_review_head": True,
        "single_added_proof_file": True,
        "exact_unmodified_H1_target": True,
        "reduction_and_statement_match_prior_source_review": True,
        "entire_proof_matches_expected_header_and_200_explicit_norm_num_cases": True,
        "witness_count": len(checked),
        "range_inclusive": [1,200],
        "all_coordinates_natural_and_nonnegative": True,
        "all_doubled_integer_equations_verified": True,
        "all_original_rational_equations_verified": True,
        "all_required_even_numerators_verified": True,
        "n_zero": "Vacuous from false premise 0<0; no missing positive case.",
        "scoped_options": {"maxRecDepth": 4096, "maxHeartbeats": 2000000},
        "forbidden_proof_source_markers": [],
        "uses_parent_theorem_as_premise_or_proof": False,
        "adds_axiom_declarations_or_weakens_statement": False,
    },
    "boundary_witnesses": {"n_1": checked[0], "n_200": checked[-1]},
    "maximum_used_coordinates": {
        key: max(row["witness"][i] for row in checked)
        for i,key in enumerate(("x","y","z","w"))
    },
    "source_fidelity": manifest["source_fidelity_reused"],
    "scope": "Existing finite H1 for 1<=n<=200. H2 for n>200 and the unrestricted parent conjecture are not established.",
    "verification_limits": {
        "lean_compilation_performed": False,
        "actual_transitive_axiom_report_verified": False,
        "official_checker_or_exact_head_CI_verified": False,
        "github_mutations": False,
        "leases_claimed": False,
        "note": "This independent source and arithmetic audit supports review. Root separately checks the actual official verdict, compiled source binding, axiom artifact, and current head before any finalization."
    }
}
(BASE / "witness_checks.json").write_text(json.dumps(checked, indent=2) + "\n")
(BASE / "REPORT.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps(report, indent=2))
