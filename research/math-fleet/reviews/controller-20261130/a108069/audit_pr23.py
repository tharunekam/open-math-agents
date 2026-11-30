#!/usr/bin/env python3
"""Reproduce the independent finite arithmetic and exact evidence identity checks."""
from pathlib import Path
import hashlib
import json
import math
import zipfile

ROOT = Path(__file__).resolve().parent

def sha256(data):
    return hashlib.sha256(data).hexdigest()

def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

report = json.loads((ROOT / "REVIEW.json").read_text())
proof = (ROOT / "proof.lean").read_bytes()
assert len(proof) == report["source"]["proof"]["bytes"]
assert sha256(proof) == report["source"]["proof"]["sha256"]
assert git_blob(proof) == report["source"]["proof"]["git_blob"]
for key in ("statement", "reduction"):
    assert git_blob((ROOT / (key + ".lean")).read_bytes()) == report["source"][key]["git_blob"]
archive = (ROOT / "verdict.zip").read_bytes()
assert sha256(archive) == report["official"]["artifact_zip_sha256"]
with zipfile.ZipFile(ROOT / "verdict.zip") as z:
    verdict = json.loads(z.read("verdict.json"))
    assert z.read("pr.txt").strip() == b"23"
assert verdict == json.loads((ROOT / "verdict.json").read_text())
assert verdict["verdict"] == "accepted"
assert verdict["target"] == report["scope"]["formal_target"]
assert verdict["problem"] == report["scope"]["closed"]
assert verdict["log"] == "'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]"
assert math.factorial(7) == 5040 > 720
pairs = [(i, j) for i in range(1, 7) for j in range(1, 7)
         if math.factorial(i) * math.factorial(j) == 720]
assert pairs == [(1, 6), (3, 5), (5, 3), (6, 1)]
assert all(i >= 1 and j >= 1 for i, j in pairs)
assert [[i, j] for i, j in pairs] == report["mathematical_review"]["positive_pairs"]
print(json.dumps({"result": "pass", "exact_target": verdict["target"],
                  "proof_sha256": sha256(proof), "pairs": pairs,
                  "candidate_count": 36,
                  "universal_upper_bound_proved": False}, indent=2))
