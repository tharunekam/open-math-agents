#!/usr/bin/env python3
"""Audit exact PR24 bytes, all 200 floor witnesses, and saved official/merge evidence.
No Lean compilation or network requests. Run: python3 audit.py
"""
from pathlib import Path
from fractions import Fraction
from collections import Counter
import hashlib
import json
import math
import re
import zipfile

ROOT = Path(__file__).resolve().parent
HEAD = "3e2801c242201774443efbffd8eb31c42dfcb235"
TARGET = "OMA.R_oeis_a338686_R1.H1"
EXPECTED = {
    "proof.lean": (8295, "499b8cd61355648de1c2c0dca6cfd56294cecdba5aa6ba1481cf7655f0d9d613", "28235733a303e2b2c1c92563b0fee613e6ce4416"),
    "reduction.lean": (807, "8c3ebb65968fa81c5fad99fa708a818a618616e151f54aeb0b3b0bbcb59b556d", "54a2796d66575e4f0744bc6e41a3844321eb8850"),
    "statement.lean": (1143, "12df7bdac8dfc80fda5a189f183374e51f99be079d8e67fa22ffbe7e0f9545aa", "218856d4087550b5615b4f3b034e5e771f9966cd"),
}
CHECKER = "0863c4994bab16c572c45e96c10ce850144e9a47"
LINTER = "914bb07844255fbc60d56444be5cb9542ddf0823"
ZIP_SHA = "71c159eded69b788e06a7683e2339aea7a8ab78a64fb859df90f854a69609ef0"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def sha(b):
    return hashlib.sha256(b).hexdigest()

def strip_comments(text):
    # This source has no strings; nested Lean block comments and line comments suffice.
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            out.extend("  ")
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            out.extend("  ")
            i += 2
        elif not depth and text.startswith("--", i):
            j = text.find("\n", i)
            if j < 0:
                break
            out.extend(" " * (j-i))
            i = j
        else:
            out.append(text[i] if not depth or text[i] == "\n" else " ")
            i += 1
    assert depth == 0
    return "".join(out)

def compact(text):
    return re.sub(r"\s+", " ", text).strip()

def save(name, data):
    (ROOT / name).write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")

manifest = json.loads((ROOT / "source_manifest.json").read_text())
assert manifest["head"] == HEAD and manifest["pr"] == 24
assert manifest["changed_files"] == ["proofs/oeis-a338686.R1.H1.lean"]
sources, texts = {}, {}
for name, (size, digest, blob) in EXPECTED.items():
    data = (ROOT / name).read_bytes()
    actual_blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    assert (len(data), sha(data), actual_blob) == (size, digest, blob)
    assert manifest["sources"][name]["git_blob_sha1"] == blob
    sources[name] = {"bytes": size, "sha256": digest, "git_blob_sha1": blob}
    texts[name] = data.decode()
assert manifest["sources"]["reduction.lean"]["unchanged_from_base"] is True
assert manifest["sources"]["statement.lean"]["unchanged_from_base"] is True

proof = strip_comments(texts["proof.lean"])
lines = [line.rstrip() for line in proof.splitlines() if line.strip()]
prefix = [
    "import OMAReductions.R_oeis_a338686_R1",
    "set_option maxRecDepth 4096 in",
    "set_option maxHeartbeats 2000000 in",
    "theorem OMA.solution : OMA.R_oeis_a338686_R1.H1 := by",
    "  intro n hn hpos",
    "  have hlow : 1 ≤ n := hpos",
    "  interval_cases n",
]
assert lines[:len(prefix)] == prefix
assert len(lines) == len(prefix) + 200
pattern = re.compile(r"  · exact ⟨(\d+), (\d+), (\d+), by norm_num⟩")
tuples = []
for line in lines[len(prefix):]:
    match = pattern.fullmatch(line)
    assert match is not None, line
    tuples.append(tuple(map(int, match.groups())))
assert not re.search(r"\b(?:sorry|admit|axiom|native_decide|unsafe|opaque|partial|run_cmd|run_tac|elab|macro)\b", proof)
assert len(re.findall(r"\btheorem\b", proof)) == 1

red = strip_comments(texts["reduction.lean"])
h1 = re.search(r"def H1 : Prop :=\s*(.*?)\s*def H2 : Prop :=", red, re.S).group(1)
h2 = re.search(r"def H2 : Prop :=\s*(.*?)\s*theorem main", red, re.S).group(1)
body = "(0 < n → ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = n)"
assert compact(h1) == "∀ n : ℕ, n ≤ 200 → " + body
assert compact(h2) == "∀ n : ℕ, 200 < n → " + body
assert "theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338686.main := by" in red
stmt = strip_comments(texts["statement.lean"])
stype = re.search(r"theorem main\s*:\s*(.*?)\s*:=\s*by\s+sorry", stmt, re.S).group(1)
assert compact(stype) == "∀ n : ℕ, 0 < n → ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = n"

checks = []
for n, (x, y, z) in enumerate(tuples, 1):
    zz = z*z
    q, r = divmod(zz, 7)
    lhs = x**5 + y*y + q
    rational_floor = math.floor(Fraction(zz, 7))
    assert x >= 0 and y >= 1 and z >= 2
    assert 0 <= r < 7 and zz == 7*q + r
    assert 7*q <= zz < 7*(q+1)
    assert q == rational_floor and lhs == n
    checks.append({
        "n": n, "x": x, "y": y, "z": z,
        "x_fifth_power": x**5, "y_squared": y*y, "z_squared": zz,
        "natural_quotient": q, "remainder": r,
        "floor_of_exact_fraction": rational_floor, "lhs": lhs,
        "y_ge_1": True, "z_ge_2": True, "exact_equation": True,
    })
assert checks[0]["n"] == 1 and checks[-1]["n"] == 200
assert tuples[0] == (0, 1, 2) and tuples[-1] == (0, 5, 35)
save("witness_checks.json", checks)

api = json.loads((ROOT / "official" / "independent_api_evidence.json").read_text())
run, artifact = api["run"], api["artifact"]
assert run["id"] == 46363522763 and run["head_sha"] == HEAD
assert run["event"] == "pull_request" and run["path"] == ".github/workflows/check-proof.yml"
assert run["status"] == "completed" and run["conclusion"] == "success"
assert any(p["number"] == 24 and p["head"] == HEAD for p in run["pull_requests"])
assert artifact["id"] == 15350768913 and artifact["name"] == "verdict"
assert artifact["workflow_run"]["id"] == run["id"]
assert artifact["workflow_run"]["head_sha"] == HEAD
zpath = ROOT / "official" / "verdict.zip"
zbytes = zpath.read_bytes()
assert len(zbytes) == artifact["size_in_bytes"] == 524
assert sha(zbytes) == ZIP_SHA and artifact["digest"] == "sha256:" + ZIP_SHA
with zipfile.ZipFile(zpath) as archive:
    assert len(archive.namelist()) == 2 and set(archive.namelist()) == {"verdict.json", "pr.txt"}
    vbytes, pbytes = archive.read("verdict.json"), archive.read("pr.txt")
assert pbytes == b"24\n"
assert vbytes == (ROOT / "official" / "verdict.json").read_bytes()
assert pbytes == (ROOT / "official" / "pr.txt").read_bytes()
verdict = json.loads(vbytes)
assert verdict["file"] == "proofs/oeis-a338686.R1.H1.lean"
assert verdict["problem"] == "oeis-a338686.R1.H1"
assert verdict["theorem"] == "OMA.solution" and verdict["target"] == TARGET
assert verdict["imports"] == "OMAReductions.R_oeis_a338686_R1"
assert verdict["ok"] is True and verdict["verdict"] == "accepted" and verdict["errors"] == []
axioms = re.fullmatch(r"'OMA.solution' depends on axioms: \[([^\]]*)\]", verdict["log"]).group(1)
axioms = [a.strip() for a in axioms.split(",")]
assert set(axioms) == ALLOWED and len(axioms) == 3

checked, merged = api["checked_merge"], api["merged_commit"]
assert checked["sha"] == "c59c5d5132bdf16c89596da79a94fe674b6a7344"
assert checked["parents"] == [manifest["base"], HEAD]
assert merged["sha"] == "04ed0fa875d29820eba49c1a95f8ff835764b2af"
assert merged["parents"] == [manifest["base"]]
assert merged["tree"] == checked["tree"] == "cc82a6aab585cb1168d10f2f91352aa557345226"
assert api["pr"]["merged"] is True and api["pr"]["head"] == HEAD
assert api["pr"]["merge_commit"] == merged["sha"] and api["pr"]["base"] == "main"
assert api["original_proof_blob"] == api["merged_proof_blob"] == EXPECTED["proof.lean"][2]
assert api["complete_merged_proof_content_identical"] is True
assert api["checker_at_head"] == api["checker_at_merged"] == CHECKER
assert api["linter_at_head"] == api["linter_at_merged"] == LINTER

report = {
    "schema": "independent-pr24-arithmetic-source-review-v1",
    "repository": "tharunekam/open-math-agents", "pr": 24, "head": HEAD,
    "reviewer": "/root/audit_pr15", "result": "pass",
    "exact_target": TARGET,
    "scope": "Every natural n with 1 <= n <= 200 has natural x,y,z with y>=1,z>=2 and x^5+y^2+floor(z^2/7)=n.",
    "sources": sources,
    "source_changed_files": manifest["changed_files"],
    "reduction_and_statement_unchanged": True,
    "exhaustive_checks": {
        "explicit_witnesses": len(checks), "verified_equations": len(checks),
        "range": [1, 200], "lower_bounds_verified": True,
        "nonzero_division_remainders": sum(c["remainder"] != 0 for c in checks),
        "remainder_counts": dict(Counter(c["remainder"] for c in checks)),
        "maximum_coordinates": dict(zip(("x", "y", "z"), map(max, zip(*tuples)))),
        "first": checks[0], "last": checks[-1],
    },
    "division_semantics": "All operands are natural numbers. Python divmod and floor of an exact Fraction were independently compared for every z^2/7. All quotients satisfy 7*q <= z^2 < 7*(q+1). The 170 nonzero-remainder cases preserve a substantive floor, rather than asserting exact rational equality.",
    "proof_structure": "The complete noncomment proof is one exact-target theorem, two scoped resource options, introductions, the definitionally equal bound hlow:1<=n from hpos:0<n, interval_cases n, and exactly 200 ordered explicit triples discharged by norm_num. No target definition, extra hypothesis or forbidden proof construct occurs.",
    "boundaries": {
        "n0": "The antecedent 0<n is false, so the case is vacuous. interval_cases uses the positive lower bound and n<=200.",
        "n1": "(x,y,z)=(0,1,2): 0+1+floor(4/7)=1.",
        "n200": "(x,y,z)=(0,5,35): 0+25+floor(1225/7)=200.",
        "n201_and_above": "Outside H1. H2 and the full conjecture remain unproved by this PR.",
    },
    "statement_placeholder": "The unchanged statement file has the catalogue's preexisting sorry. This proof uses H1, not that theorem body. The actual transitive axiom log has no sorryAx.",
    "official_verification": {
        "run": run["id"], "event": run["event"], "head": run["head_sha"],
        "artifact_id": artifact["id"], "zip_bytes": len(zbytes), "zip_sha256": sha(zbytes),
        "verdict_json_bytes": len(vbytes), "verdict_json_sha256": sha(vbytes),
        "verdict": verdict["verdict"], "errors": verdict["errors"], "actual_axioms": axioms,
    },
    "merged_commit": merged["sha"], "merged_tree_equals_checked_tree": True,
    "no_new_lean_run": True, "no_remote_mutations_by_reviewer": True,
}
save("REPORT.json", report)
receipt = {
    "schema": "independent-pr24-finalization-v1",
    "reviewer": "/root/audit_pr15", "observed_utc": api["observed_utc"],
    "result": "Accepted exact target and merged bytes independently verified.",
    "repository": "tharunekam/open-math-agents", "pr": 24, "head": HEAD,
    "math_review": {
        "report_sha256": sha((ROOT / "REPORT.json").read_bytes()),
        "witness_checks_sha256": sha((ROOT / "witness_checks.json").read_bytes()),
        "audit_script_sha256": sha(Path(__file__).read_bytes()),
        "all_200_floor_equations": True, "lower_bounds_and_boundaries": True,
        "proof_sha256": EXPECTED["proof.lean"][1], "proof_blob": EXPECTED["proof.lean"][2],
    },
    "official_run": run, "artifact": {
        "id": artifact["id"], "zip_bytes": len(zbytes), "zip_sha256": sha(zbytes),
        "zip_matches_github_artifact_digest": True,
        "payload_matches_extracted_local_files": True,
        "verdict": verdict["verdict"], "target": verdict["target"], "actual_axioms": axioms,
        "errors": [], "pr_txt": pbytes.decode(),
    },
    "checked_merge": checked, "merged_commit": merged,
    "entire_tree_identity": True, "merged_proof_content_identity": True,
    "checker_blob": CHECKER, "linter_blob": LINTER,
    "pr_metadata": api["pr"],
    "merge_actor_note": api["merge_actor_note"],
    "scope_limit": "Finite registered H1 only; no full OEIS conjecture closure and no acceptance claim in another upstream repository.",
    "reviewer_remote_writes": False, "reviewer_leases_claimed": False,
}
save("INDEPENDENT_FINALIZATION.json", receipt)
print(json.dumps({
    "result": "pass", "witnesses": len(checks), "target": TARGET,
    "official_verdict": verdict["verdict"], "merged_commit": merged["sha"],
    "report_sha256": sha((ROOT/"REPORT.json").read_bytes()),
    "finalization_sha256": sha((ROOT/"INDEPENDENT_FINALIZATION.json").read_bytes()),
}, indent=2))

