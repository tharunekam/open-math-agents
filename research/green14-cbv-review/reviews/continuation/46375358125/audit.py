#!/usr/bin/env python3
"""Recheck retained actual artifact, immutable source bindings and all 300 witnesses.

No network access, repository mutation or Lean execution is performed.
"""
from pathlib import Path
from math import isqrt
import hashlib
import io
import json
import re
import zipfile

ROOT = Path(__file__).resolve().parent
HEAD = "e76a477a28e5f3180e0da953c58d078f2ee756d8"
RUN = 46375358125
JOB = 141701493647
ARTIFACT = 15356811304
ZIP_SHA = "195953becf8d0223d068be3a4a07b962f687396843303ef55aee7c3d69fc20cf"
PROOF_SHA = "f0f1d74bd6ecb8f352fc8962c57ef871d36dd6e95881cc6230d73f76afb60bed"
PROOF_BLOB = "1799f2ba93a4924dd2aba1c24caeeac78bf83b70"
TARGET = "OMA.R_oeis_a387940_R1.H1"


def fingerprint(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def read_json(name):
    return json.loads((ROOT / name).read_text())


def main():
    run, jobs, metadata = map(read_json, ("run.json", "jobs.json", "metadata.json"))
    assert run["id"] == RUN and run["head_sha"] == HEAD
    assert run["event"] == "push" and run["status"] == "completed" and run["conclusion"] == "success"
    assert len(jobs["jobs"]) == 1
    job = jobs["jobs"][0]
    assert job["id"] == JOB and job["run_id"] == RUN
    assert job["name"] == "finite (oeis-a387940.R1.H1)" and job["conclusion"] == "success"
    assert len(metadata["artifacts"]) == 1
    meta = metadata["artifacts"][0]
    assert meta["id"] == ARTIFACT and meta["workflow_run"]["id"] == RUN
    assert meta["workflow_run"]["head_sha"] == HEAD and meta["digest"] == "sha256:" + ZIP_SHA
    raw_zip = (ROOT / "actual-artifact.zip").read_bytes()
    assert len(raw_zip) == meta["size_in_bytes"] == 5103
    assert fingerprint(raw_zip)["sha256"] == ZIP_SHA
    expected_members = {"checker.log", "lean-version.txt", "oeis-a387940.R1.H1.lean", "result.json", "verdict.json"}
    members = {}
    with zipfile.ZipFile(io.BytesIO(raw_zip)) as archive:
        assert len(archive.namelist()) == len(expected_members) and set(archive.namelist()) == expected_members
        for name in expected_members:
            data = archive.read(name)
            assert data == (ROOT / "artifact" / name).read_bytes()
            members[name] = fingerprint(data)
    proof = (ROOT / "artifact/oeis-a387940.R1.H1.lean").read_bytes()
    assert fingerprint(proof) == {"bytes": 48482, "sha256": PROOF_SHA, "git_blob": PROOF_BLOB}
    bindings = {}
    for path in sorted((ROOT / "source-bindings").glob("*.json")):
        binding = json.loads(path.read_text())
        assert binding["ref"] == HEAD
        assert fingerprint((ROOT / binding["retained_path"]).read_bytes()) == {
            key: binding[key] for key in ("bytes", "sha256", "git_blob")}
        assert binding["repository_path"] not in bindings
        bindings[binding["repository_path"]] = binding
    assert len(bindings) == 9
    assert bindings["tools/check.sh"]["git_blob"] == "0863c4994bab16c572c45e96c10ce850144e9a47"
    assert bindings["tools/lint.py"]["git_blob"] == "914bb07844255fbc60d56444be5cb9542ddf0823"
    assert bindings[".github/workflows/continuation-proof-review.yml"]["git_blob"] == "30f45cb966869a5a6a484db36ea6e6ac6ca561f2"
    manifest = read_json("immutable/research/continuation-proof-review/finite/inputs.json")
    expected = manifest["proofs"]["oeis-a387940.R1.H1"]
    assert expected["proof"] == fingerprint(proof)
    for kind in ("reduction", "statement"):
        assert expected[kind] == fingerprint((ROOT / "immutable" / expected[kind + "_path"]).read_bytes())
    result, verdict = map(read_json, ("artifact/result.json", "artifact/verdict.json"))
    assert result["run_head"] == HEAD and result["run_id"] == str(RUN)
    assert result["proof"] == fingerprint(proof)
    for kind, path in [("manifest", "finite/inputs.json"), ("runner", "run_finite.py")]:
        assert result[kind] == fingerprint((ROOT / "immutable/research/continuation-proof-review" / path).read_bytes())
    assert result["verdict"] == members["verdict.json"]
    assert result["checker_log"] == members["checker.log"]
    assert result["actual_verdict"] == verdict
    assert result["exit_code"] == 0 and result["checker_accepted"] is True and result["inputs_verified"] is True
    assert result["command"] == ["bash", "tools/check.sh", "proofs/oeis-a387940.R1.H1.lean", "/mnt/oma/finite-result/verdict.json"]
    assert result["normal_pr_acceptance"] is False and result["parent_conjecture_proved"] is False
    assert result["target_claim_or_lease_created"] is False and result["source_mutated"] is False
    assert verdict["verdict"] == "accepted" and verdict["errors"] == [] and verdict["ok"] is True
    assert verdict["target"] == TARGET and verdict["problem"] == "oeis-a387940.R1.H1"
    assert verdict["file"] == expected["file"] and verdict["imports"] == expected["import"]
    assert verdict["type"] == "step" and verdict["theorem"] == "OMA.solution"
    axiom_match = re.fullmatch(r"'OMA\.solution' depends on axioms: \[([^\]]*)\]", verdict["log"].strip())
    assert axiom_match
    axioms = [x.strip() for x in axiom_match[1].split(",")]
    assert axioms == ["propext", "Classical.choice", "Quot.sound"]
    assert sorted(axioms) == result["axioms"] and "sorryAx" not in verdict["log"]
    version = (ROOT / "artifact/lean-version.txt").read_text()
    assert "version 4.33.1," in version and "commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
    job_log = (ROOT / "job.log").read_text()
    assert re.search(r"git log -1 --format=%H\n[^\n]* " + HEAD + r"\n", job_log)
    assert "SHA256 digest of uploaded artifact zip is " + ZIP_SHA in job_log
    commit = read_json("commit.json")
    assert commit["sha"] == HEAD and commit["tree"]["sha"] == "ae26022dee069c42b51a0d0b9f7475f5509443f2"
    assert [p["sha"] for p in commit["parents"]] == ["29295efc39dfda3a54f5508f48629fef2c1f7b51"]
    workflow = (ROOT / "immutable/.github/workflows/continuation-proof-review.yml").read_text()
    assert "id: [oeis-a387940.R1.H1]" in workflow and "green14-cache:" not in workflow
    assert "timeout-minutes: 60" in workflow
    text = proof.decode()
    assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", text)
    assert "theorem OMA.solution : " + TARGET + " := by\n  intro n hn hpos\n" in text
    header, body = text.split("  interval_cases n\n", 1)
    pattern = re.compile(r"  · exact ⟨(\d+), by decide \+kernel, by exact Nat\.Prime\.mul_isAlmostPrime_two \(p := (\d+)\) \(q := (\d+)\) \(by decide \+kernel\) \(by decide \+kernel\), (\d+), by norm_num⟩")
    lines = body.splitlines()
    assert len(lines) == 300
    for n, line in enumerate(lines, 1):
        match = pattern.fullmatch(line)
        assert match
        k, p, q, m = map(int, match.groups())
        assert p != q and p * q == k and n*n + k == m*m
        assert all(pr >= 2 and all(pr % d for d in range(2, isqrt(pr) + 1)) for pr in (p, q))
        assert all(k % (d*d) for d in range(2, isqrt(k) + 1))
    reduction = (ROOT / "immutable/reductions/oeis-a387940.R1.lean").read_text()
    h1 = re.search(r"def H1 : Prop :=\n(.*?)(?=\n\n)", reduction, re.S)[1]
    assert " ".join(h1.split()) == "∀ n : ℕ, n ≤ 300 → (1 ≤ n → ∃ k : ℕ, Squarefree k ∧ k.IsSemiprime ∧ IsSquare (n ^ 2 + k))"
    report = {
        "schema": "independent-actual-repaired-proof-review-v1",
        "decision": "PASS_ACTUAL_HOSTED_UNCHANGED_CHECKER_AND_EXACT_SOURCE",
        "repository": "tharunekam/open-math-agents", "run_id": RUN, "job_id": JOB,
        "head_sha": HEAD, "tree_sha": commit["tree"]["sha"],
        "artifact_id": ARTIFACT, "artifact_zip": fingerprint(raw_zip),
        "actual_artifact_members": members,
        "immutable_source_bindings": bindings,
        "exact_target": TARGET,
        "actual_verdict": verdict, "actual_transitive_axioms": axioms,
        "actual_checker_exit_code": result["exit_code"], "actual_elapsed_seconds": result["elapsed_seconds"],
        "root_qualified_statement_guard": "Unchanged checker appends example : _root_.OMA.R_oeis_a387940_R1.H1 := _root_.OMA.solution before compilation and actual named axiom audit.",
        "independent_witness_cases_recomputed_from_actual_artifact": 300,
        "mathematical_scope": "For every natural n with 1 <= n <= 300, an explicit squarefree semiprime k makes n^2+k a square. n=0 is vacuous under the existing 1<=n premise. No minimality and no n>300 assertion.",
        "pinned_runtime": {"formal_conjectures": manifest["formal_conjectures_commit"], "mathlib": manifest["mathlib_commit"], "lean_version": version.strip()},
        "source_and_workflow_review": "Frozen exact proof copied to its official proof path; unchanged official checker and linter; exact reduction and statement inputs checked; dependency and compiler pins verified by executed runner. Only repaired A387940 matrix job ran. No cache or A276825 rerun.",
        "execution_bounds": {"whole_job_minutes": 60, "outer_checker_timeout_seconds": 3300, "official_import_build_timeout_seconds": 1200, "official_submission_timeout_seconds": 1800},
        "scope_flags": {"hosted_checker_accepted": True, "normal_pr_acceptance": False, "parent_conjecture_proved": False, "remote_mutations_by_this_review": False, "local_lean_execution_by_this_review": False},
        "next_gate": "Publish this identical proof under an authorized exact target and obtain ordinary main-bound PR verification at its exact head; this push diagnostic does not replace that normal gate.",
        "sources": {"run": f"https://github.com/tharunekam/open-math-agents/actions/runs/{RUN}", "job": f"https://github.com/tharunekam/open-math-agents/actions/runs/{RUN}/job/{JOB}", "commit": f"https://github.com/tharunekam/open-math-agents/commit/{HEAD}"}
    }
    (ROOT / "INDEPENDENT_REVIEW.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"decision": report["decision"], "proof_sha256": PROOF_SHA,
                      "actual_axioms": axioms, "all_witnesses": 300,
                      "receipt_sha256": fingerprint((ROOT / "INDEPENDENT_REVIEW.json").read_bytes())["sha256"]}))


if __name__ == "__main__":
    main()
