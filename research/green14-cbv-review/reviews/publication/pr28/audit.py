#!/usr/bin/env python3
"""Recheck PR28's actual ordinary-checker artifact and exact source binding."""
from pathlib import Path
import hashlib
import json
import re
import zipfile

ROOT = Path(__file__).resolve().parent
HEAD = "b21622c9daece290391ff476b244e7e18c7a6186"
TARGET = "OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1.H1"
THEOREM = "OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R1.main"
FILE = "reductions/Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R1.lean"
ZIP_SHA = "6cd89ea670007701bf938d77f8b268bad99001d2ad2231f719267a91e1e87ac2"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def main():
    evidence = json.loads((ROOT / "api_evidence.json").read_text())
    source = (ROOT / "reduction.lean").read_bytes()
    parent = (ROOT / "registered_parent.lean").read_bytes()
    assert evidence["head"] == HEAD
    assert len(source) == 3379 and sha(source) == "29d9ae752c7db35fed715c60cf703908d982750ef490740bc5c4e8970dd8302f"
    assert blob(source) == evidence["source"]["git_blob"] == "e7eca2d401cd73182a19a5b41e8d4c3421c7c513"
    assert blob(parent) == "3c13ae02855a990d0a05c3d0dac4b8d1aaae58c6"
    assert evidence["only_changed_file"] == [{"filename": FILE, "status": "added", "sha": blob(source), "additions": 68, "deletions": 0}]
    assert evidence["normal_run"] == {"id": 46371945630, "event": "pull_request", "status": "completed", "conclusion": "success", "head_sha": HEAD}
    assert evidence["job"]["id"] == 141690574673 and evidence["job"]["conclusion"] == "success"
    assert evidence["checked_merge"] == {
        "sha": "9ba8ab7f22d70b949ba01501650d2be14581095a",
        "tree": "a0114cd85a7f7ad97bd9fe0cee80347189b9d219",
        "parents": ["8f25765fb90e6a449159638d3082a1cd62b03583", HEAD]}
    assert {x["path"]: x["git_blob"] for x in evidence["unchanged_gates"]} == {
        "tools/check.sh": "0863c4994bab16c572c45e96c10ce850144e9a47",
        "tools/lint.py": "914bb07844255fbc60d56444be5cb9542ddf0823",
        ".github/workflows/check-proof.yml": "4fae001ee37ca1939c5f26e07aab927b2a77c91f"}
    zipped = (ROOT / "official/verdict.zip").read_bytes()
    assert len(zipped) == 944 and sha(zipped) == ZIP_SHA
    assert evidence["artifact"]["id"] == 15355177303 and evidence["artifact"]["digest"] == "sha256:" + ZIP_SHA
    assert evidence["artifact"]["workflow_run"]["head_sha"] == HEAD
    with zipfile.ZipFile(ROOT / "official/verdict.zip") as archive:
        assert sorted(archive.namelist()) == ["pr.txt", "verdict.json"]
        for name in archive.namelist():
            assert archive.read(name) == (ROOT / "official" / name).read_bytes()
    assert (ROOT / "official/pr.txt").read_text().strip() == "28"
    verdict = json.loads((ROOT / "official/verdict.json").read_text())
    assert verdict["verdict"] == "accepted" and verdict["ok"] is True and verdict["errors"] == []
    assert verdict["file"] == FILE and verdict["type"] == "reduction"
    assert verdict["target"] == TARGET and verdict["theorem"] == THEOREM
    assert verdict["kind"] == "known" and verdict["polarity"] == "proof"
    assert verdict["prerequisite"] == evidence["parent"]["path"]
    hypotheses = re.findall(r"def H[1-4] : Prop :=\n(.*?)(?=\n\ndef |\n\ntheorem main)", source.decode(), re.S)
    assert len(hypotheses) == 4 and verdict["hypotheses"] == [h.strip() for h in hypotheses]
    expected_report = "'" + THEOREM + "' depends on axioms: [propext]"
    assert verdict["log"].count(expected_report) == 1
    assert not re.search(r"sorryAx|\berror:", verdict["log"])
    log = (ROOT / "official/job_checkout_excerpt.log").read_text()
    assert evidence["checked_merge"]["sha"] in log and ZIP_SHA in log
    assert 'tools/check.sh "$FILE" verdict.json' in log and "accepted - kernel accepted" in log
    merged = evidence["merged"]
    assert merged["sha"] == "1d471b463a7a77e3da1deca46b701eb13292fca6"
    assert merged["tree"] == "f855513c85812abefc78c2f63562a331a291c58e"
    assert merged["parents"] == ["9b070864d45f608dd5f3a25c4c9df7e217fbebbe"]
    assert merged["sole_change"] == evidence["only_changed_file"]
    assert merged["source_git_blob"] == blob(source) and merged["exact_source_bytes_equal_checked"] is True
    assert merged["pr"]["merged"] is True and merged["pr"]["head"] == HEAD and merged["pr"]["merge_commit_sha"] == merged["sha"]
    assert merged["root_submitted_merge_request"] is False
    assert merged["entire_tree_identical_to_checked_merge"] is False
    assert merged["intervening_base_changes"] == [
        {"filename": "proofs/Erdos386.erdos_386.variants.forall.R1.H1.lean", "status": "added", "sha": "3af10fba1e5bc582b3bc421d902358224bb099f2", "additions": 50, "deletions": 0},
        {"filename": "proofs/oeis-a303429.R1.H1.lean", "status": "added", "sha": "14cd632e725acc6416e50d5c5f5af726077cca7f", "additions": 210, "deletions": 0}]
    assert {x["path"]: x["git_blob"] for x in merged["identical_checked_dependency_and_gate_blobs"]} == {
        evidence["parent"]["path"]: "3c13ae02855a990d0a05c3d0dac4b8d1aaae58c6",
        **{x["path"]: x["git_blob"] for x in evidence["unchanged_gates"]}}
    report = {
        "schema": "independent-pr28-official-finalization-gate-v1",
        "decision": "PASS_OFFICIAL_ARTIFACT_AND_MERGED_EXACT_SOURCE",
        "repository": evidence["repository"], "pr": 28, "exact_head": HEAD,
        "normal_run_id": 46371945630, "job_id": 141690574673,
        "artifact_id": 15355177303, "artifact_bytes": 944, "artifact_sha256": ZIP_SHA,
        "actual_verdict": verdict["verdict"], "actual_errors": [], "actual_transitive_axioms": ["propext"],
        "checked_merge": evidence["checked_merge"], "source_git_blob": blob(source),
        "source_sha256": sha(source), "source_bytes": len(source),
        "exact_registered_parent": TARGET, "accepted_declaration": THEOREM,
        "child_hypotheses_match_actual_source": True,
        "unchanged_gates": evidence["unchanged_gates"],
        "prior_complete_case_partition_review": evidence["prior_independent_audit"],
        "mathematical_scope": "Registers four exhaustive ordinary coloring cases for the original gap-112 H1. The actual accepted theorem is H1 -> H2 -> H3 -> H4 -> registered parent. This is an accepted reduction, not four terminal proofs or an unconditional proof of the parent.",
        "local_lean_compilation_performed": False,
        "remote_mutations_performed": False,
        "merge_outcome": merged,
        "run_url": "https://github.com/tharunekam/open-math-agents/actions/runs/46371945630",
        "source_url": "https://github.com/tharunekam/open-math-agents/blob/" + HEAD + "/" + FILE
    }
    (ROOT / "INDEPENDENT_FINALIZATION.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"decision": report["decision"], "receipt_sha256": sha((ROOT / "INDEPENDENT_FINALIZATION.json").read_bytes()), "receipt_bytes": (ROOT / "INDEPENDENT_FINALIZATION.json").stat().st_size}, indent=2))


if __name__ == "__main__":
    main()
