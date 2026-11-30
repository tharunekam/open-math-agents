#!/usr/bin/env python3
"""Independent review of the exact Lean file. Does not read author witness/generator data."""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path("/workspace/scratch/83720da5f220")
PROOF = ROOT / "rolling/a303429/oeis-a303429.R1.H1.lean"
OUT = ROOT / "rolling/a303429/review"
REDUCTION = ROOT / "rolling/next_target/sources/reductions/oeis-a303429.R1.lean"
STATEMENT = ROOT / "rolling/next_target/sources/statements/oeis-a303429.lean"
EXPECTED_SHA256 = "68c2af8daed8e9af1543a5bbcc963f48e56ae3e07fb61e342b02d6cd04e0466a"
TARGET = "OMA.R_oeis_a303429_R1.H1"

def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

proof_bytes = PROOF.read_bytes()
assert hashlib.sha256(proof_bytes).hexdigest() == EXPECTED_SHA256
assert len(proof_bytes) == 10342
assert blob(REDUCTION.read_bytes()) == "275fa10c10df88db9f62e21073a5843e18320c70"
assert blob(STATEMENT.read_bytes()) == "245281df6b50529c61692b4dec94df57a5bee3a7"
source = proof_bytes.decode("utf-8")
lines = source.splitlines()
assert lines[:2] == ["import OMAReductions.R_oeis_a303429_R1", "import Mathlib"]
assert lines[3:6] == [
    "-- Agent: ChatGPT",
    "-- Model: GPT-6 Astra Pro",
    "-- Exact finite leaf: n <= 200. The n > 200 part remains unresolved.",
]
assert lines[6:11] == [
    "namespace OMA", "",
    "theorem solution : OMA.R_oeis_a303429_R1.H1 := by",
    "  intro n hn",
    "  interval_cases n",
]
assert lines[11:13] == ["  · intro h; omega", "  · intro h; omega"]
assert lines[-2:] == ["", "end OMA"]
assert len(lines) == 214
assert lines[2] == ""
assert source.endswith("\n")

body = lines[13:-2]
assert len(body) == 199
pattern = re.compile(r"  · intro _; exact ⟨([0-9]+), ([0-9]+), ([0-9]+), ([0-9]+), by norm_num⟩")
witnesses = []
for n, line in enumerate(body, start=2):
    match = pattern.fullmatch(line)
    assert match is not None, (n, line)
    k, m, x, y = map(int, match.groups())
    lhs = pow(3, k) + pow(5, m) + x*x + y*y
    assert lhs == n, (n, k, m, x, y, lhs)
    witnesses.append({"n":n,"k":k,"m":m,"x":x,"y":y,"lhs":lhs})
assert [w["n"] for w in witnesses] == list(range(2,201))

reduction = REDUCTION.read_text()
match = re.search(r"def H1 : Prop :=\s*(.*?)\n\n/-- The open part", reduction, re.S)
assert match is not None
expected_h1 = "∀ n : ℕ, n ≤ 200 → (1 < n → ∃ k m x y : ℕ, 3 ^ k + 5 ^ m + x ^ 2 + y ^ 2 = n)"
assert " ".join(match.group(1).split()) == expected_h1

# Strict grammar above already excludes any added command, declaration, tactic or
# reference. This additional scan records the explicit trust boundary.
code = re.sub(r"--[^\n]*", "", source)
banned = re.findall(
    r"\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac|run_cmd|set_option|"
    r"implemented_by|extern|elab|macro)\b|\bdecide\s*\+native", code)
assert not banned, banned
assert ".main" not in code
assert "OMA.S_oeis_a303429" not in code
assert len(re.findall(r"^theorem ", code, re.M)) == 1

OUT.mkdir(parents=True, exist_ok=True)
witness_json = (json.dumps(witnesses, indent=2) + "\n").encode()
(OUT / "independently_parsed_witnesses.json").write_bytes(witness_json)
report = {
    "reviewer": "independent repository_state agent",
    "verdict": "pass",
    "review_stage": "independent exact-source and arithmetic review",
    "kernel_checked": False,
    "official_checker_checked": False,
    "proof_path": str(PROOF),
    "target": TARGET,
    "theorem": "OMA.solution",
    "proof_sha256": EXPECTED_SHA256,
    "proof_git_blob": blob(proof_bytes),
    "proof_bytes": len(proof_bytes),
    "source_main": "8f25765fb90e6a449159638d3082a1cd62b03583",
    "source_reduction_blob": blob(REDUCTION.read_bytes()),
    "source_statement_blob": blob(STATEMENT.read_bytes()),
    "proof_parse": {
        "imports": lines[:2],
        "theorem_declarations": 1,
        "case_bullets": 201,
        "vacuous_cases": [0,1],
        "witness_cases": 199,
        "first_witness_n": 2,
        "last_witness_n": 200,
        "all_cases_present_once": True,
        "all_integer_equalities_recomputed": True,
        "all_witness_coordinates_nonnegative": True,
        "admitted_parent_main_referenced": False,
        "explicit_admissions_or_new_axioms": False,
        "native_decision_or_custom_tactics": False,
        "extra_commands_or_declarations": False,
    },
    "arithmetic_statistics": {
        "max_k":max(w["k"] for w in witnesses),
        "max_m":max(w["m"] for w in witnesses),
        "max_x":max(w["x"] for w in witnesses),
        "max_y":max(w["y"] for w in witnesses),
        "zero_k_cases":sum(w["k"]==0 for w in witnesses),
        "zero_m_cases":sum(w["m"]==0 for w in witnesses),
        "zero_square_cases":sum(w["x"]==0 or w["y"]==0 for w in witnesses),
    },
    "independent_witness_artifact_sha256":hashlib.sha256(witness_json).hexdigest(),
    "method":"Parse tuple literals from exact proof bytes; recompute Python integer powers/squares; do not read generator or author witness data.",
    "control_flow":"After intro n hn, interval_cases n uses natural lower bound 0 and upper bound 200; the first two implications are vacuous, remaining cases introduce and discharge the exact existential.",
    "remaining_gate":"Existing unmodified checker must compile these exact bytes, enforce its root-qualified target guard, and report only allowed axioms.",
    "scope":"Finite H1 only. H2 and the unbounded parent remain unresolved.",
    "remote_mutations":False,
}
(OUT / "REVIEW.json").write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps(report,indent=2))
print("review_sha256:", hashlib.sha256((OUT/"REVIEW.json").read_bytes()).hexdigest())
