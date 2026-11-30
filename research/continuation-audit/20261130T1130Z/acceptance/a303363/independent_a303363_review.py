#!/usr/bin/env python3
"""Replay source/record checks and finite arithmetic, without rerunning Lean."""
from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
SOURCES = HERE / "sources"


def read_json(name):
    return json.loads((SOURCES / name).read_text(encoding="utf-8"))


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def entries(tree):
    assert tree["truncated"] is False
    return {entry["path"]: entry for entry in tree["tree"]}


def review():
    manifest = json.loads((HERE / "SOURCES_MANIFEST.json").read_text())
    for item in manifest["sources"]:
        raw = (SOURCES / item["path"]).read_bytes()
        assert len(raw) == item["bytes"]
        assert sha256(raw) == item["sha256"]

    metadata = {entry["local_path"]: entry for entry in read_json("SOURCE_BLOBS.json")}
    for name, info in metadata.items():
        assert git_blob((SOURCES / name).read_bytes()) == info["git_blob"]

    proof = (SOURCES / "proof.lean").read_bytes()
    footer = (SOURCES / "ACTUAL-CHECKER-FOOTER.lean.txt").read_bytes()
    text = proof.decode("utf-8")
    official = read_json("OFFICIAL-RECEIPT.json")
    pins = read_json("PINS.json")
    guard = read_json("GUARD.json")
    verdict = read_json("verdict.json")
    prior_review = read_json("OFFICIAL-CLEAN-HEAD-REVIEW.json")
    compiler = (SOURCES / "official-compiler-output.log").read_text()
    expected_hash = "c7afcb6ec928471f344a5506276c4307156e8809774fcb3a314c4a7212fcd63d"
    expected_blob = "ca0b9063b460d0c9afbf21142ef6223b28dc3490"
    clean = "c820fd0ac5fa3f7510c8fadf815681bc9673e090"
    parent = "15704bd6f3154f8b74e440a678d15c0477c3efdf"
    assert len(proof) == 2564 and len(text.splitlines()) == 86
    assert sha256(proof) == expected_hash == official["proof_sha256"] == pins["proof_sha256"]
    assert official["source_sha256_after"] == guard["proof_sha256"] == expected_hash
    assert git_blob(proof) == expected_blob == official["git_blob"]
    assert official["candidate_head"] == guard["candidate_head"] == clean
    assert official["base_head"] == parent
    assert footer.decode() == guard["guard_utf8"]
    assert len(footer) == 93
    assert footer.decode() == "\nexample : _root_.OMA.R_oeis_a303363_R1.H1 := _root_.OMA.solution\n#print axioms OMA.solution\n"
    checked_hash = sha256(proof + footer)
    assert checked_hash == guard["checked_input_sha256"] == official["checked_input_sha256"]
    assert checked_hash == "916e78748395382e299e97fbde7334c331da850c470d93a2c2080a0f0e9ebee4"
    assert official["verdict"] == verdict["verdict"] == "accepted"
    assert official["official_attempted"] is True and official["exit_code"] == 0
    assert official["unchanged_official_checker"] is True
    assert verdict["ok"] is True and verdict["errors"] == []
    assert verdict["target"] == "OMA.R_oeis_a303363_R1.H1"
    assert verdict["theorem"] == "OMA.solution"
    assert verdict["file"] == "proofs/oeis-a303363.R1.H1.lean"
    assert verdict["imports"] == "OMAReductions.R_oeis_a303363_R1"
    assert verdict["prerequisite"] == "reductions/oeis-a303363.R1.lean"
    assert sha256((SOURCES / "verdict.json").read_bytes()) == official["verdict_sha256"]
    axiom_line = "'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]"
    assert compiler == axiom_line + "\n" and verdict["log"] == axiom_line
    assert official["actual_axioms"] == ["propext", "Classical.choice", "Quot.sound"]
    for original, local in [("EVIDENCE.json", "OFFICIAL-RECEIPT.json"),
                            ("verdict.json", "verdict.json"),
                            ("GUARD.json", "GUARD.json"),
                            ("ACTUAL-CHECKER-FOOTER.lean.txt", "ACTUAL-CHECKER-FOOTER.lean.txt"),
                            ("official-compiler-output.log", "official-compiler-output.log")]:
        assert sha256((SOURCES / local).read_bytes()) == prior_review["artifact_sha256"][original]

    commit = read_json("CLEAN_COMMIT.json")
    diff = read_json("CLEAN_DIFF.json")
    assert commit["sha"] == clean
    assert [item["sha"] for item in commit["parents"]] == [parent]
    assert commit["tree"]["sha"] == pins["candidate_tree"]
    assert diff["base"] == parent and diff["head"] == clean
    assert [(f["filename"], f["status"]) for f in diff["files"]] == [(verdict["file"], "added")]
    base_root = entries(read_json("BASE_ROOT.json"))
    checker_root = entries(read_json("CHECKER_ROOT.json"))
    for directory in ["tools", "data", "statements", "reductions"]:
        assert base_root[directory] == checker_root[directory]
    tools = entries(read_json("TOOLS_TREE.json"))
    data = entries(read_json("DATA_TREE.json"))
    assert base_root["tools"]["sha"] == read_json("TOOLS_TREE.json")["sha"]
    assert base_root["data"]["sha"] == read_json("DATA_TREE.json")["sha"]
    for path, blob in official["checker_blobs"].items():
        assert tools[path.split("/")[-1]]["sha"] == blob == pins["checker_git_blobs"][path]
    for path, blob in official["data_blobs"].items():
        assert data[path.split("/")[-1]]["sha"] == blob == pins["data_git_blobs"][path]
    for path, local in [("statements/oeis-a303363.lean", "statement.lean"),
                        ("reductions/oeis-a303363.R1.lean", "reduction.lean")]:
        assert metadata[local]["git_blob"] == official["merged_import_blobs"][path]
        assert official["merged_import_blobs"][path] == pins["merged_import_blobs"][path]

    assert re.findall(r"^import (.+)$", text, re.M) == ["OMAReductions.R_oeis_a303363_R1"]
    assert "theorem OMA.solution : OMA.R_oeis_a303363_R1.H1 := by" in text
    assert "decide +kernel" in text
    assert not re.search(r"\b(sorry|axiom|unsafe|native_decide|run_tac|run_elab)\b", text)
    reduction = (SOURCES / "reduction.lean").read_text()
    assert "def H1 : Prop :=\n  ∀ n : ℕ, n ≤ 41 →\n    (1 < n → 0 < a n)" in reduction
    assert "def H2 : Prop :=\n  ∀ n : ℕ, 41 < n →\n    (1 < n → 0 < a n)" in reduction
    statement = (SOURCES / "statement.lean").read_text()
    assert "x ≤ y ∧ c ≤ d ∧ 2 ∣ c ∧ x * (x + 1) / 2 + y * (y + 1) / 2 + 2 ^ c + 2 ^ d = n" in statement

    rows = [tuple(map(int, row)) for row in re.findall(
        r"^  \| (\d+) => \((\d+), (\d+), (\d+), (\d+)\)$", text, re.M)]
    assert [row[0] for row in rows] == list(range(2, 42))
    table = []
    for n, x, y, c, d in rows:
        assert 0 <= x <= y and 0 <= c <= d and c % 2 == 0
        assert x * (x + 1) // 2 + y * (y + 1) // 2 + 2**c + 2**d == n
        assert y*y <= 2*n and 2**d <= n
        assert x <= y <= math.isqrt(2*n) and c <= d <= n.bit_length()-1
        limit, exponent_limit = math.isqrt(2*n), n.bit_length()-1
        count = sum(
            u*(u+1)//2 + v*(v+1)//2 + 2**i + 2**j == n
            for u in range(limit+1) for v in range(u, limit+1)
            for i in range(0, exponent_limit+1, 2) for j in range(i, exponent_limit+1)
        )
        assert count > 0
        table.append({"n": n, "witness": [x,y,c,d], "count": count})
    assert sum(row["count"] for row in table) == 249
    assert table[0]["count"] == 1 and table[-1]["count"] == 9

    main = read_json("MAIN_REF.json")["object"]["sha"]
    merged = read_json("INTEGRATING_MAIN_COMMIT.json")
    assert merged["sha"] == main == "0359fcdc807047ee0eda3b5c83418506e3ac8874"
    assert [x["sha"] for x in merged["parents"]] == ["cf2c0f4d6dd3b92818d39e18fb116f3f87254884", clean]
    ancestry = read_json("ANCESTRY_COMPARISON_PROJECTION.json")
    assert ancestry["merge_base_commit"]["sha"] == clean and ancestry["behind_by"] == 0
    main_proof = read_json("MAIN_PROOF_METADATA.json")
    assert main_proof["sha"] == expected_blob and main_proof["bytes_equal_to_clean"] is True
    pr = read_json("PR126_SNAPSHOT.json")
    assert pr["number"] == 126 and pr["head"]["sha"] == clean
    assert pr["state"] == "open" and pr["merged"] is False and pr["merged_at"] is None
    assert read_json("WORKER_REF.json")["object"]["sha"] == "c49ddeeea09c4f50ebd29898edc28058efd2bd66"

    return {
        "verdict": "PASS",
        "target": "oeis-a303363.R1.H1",
        "source_sha256": expected_hash,
        "source_git_blob": expected_blob,
        "source_bytes": len(proof),
        "candidate_head": clean,
        "candidate_parent": parent,
        "checked_source_plus_footer_sha256": checked_hash,
        "recorded_official_verdict": "accepted",
        "recorded_actual_axioms": official["actual_axioms"],
        "independent_kernel_replay_performed": False,
        "independent_integer_witness_rows_checked": len(rows),
        "independent_exact_cardinality_sum": sum(r["count"] for r in table),
        "finite_table": table,
        "eight_checker_data_import_blob_bindings": "PASS",
        "published_pr": 126,
        "git_integration": {"commit": main, "clean_head_is_parent": True, "accepted_blob_present": True},
        "pr_metadata_at_snapshot": {"state": pr["state"], "merged": pr["merged"], "merged_at": pr["merged_at"], "observed_at": pr["observed_at"]},
        "publication_status_caveat": "Git integration is confirmed, while the captured PR metadata still reports open/unmerged. The owner/coordinator must reconcile publication status.",
        "scope": "Exactly natural n=2 through41; H2 for n>41 and unrestricted positivity are not proved by this file.",
        "sources_manifest_sha256": sha256((HERE / "SOURCES_MANIFEST.json").read_bytes()),
        "reviewer_sha256": sha256(Path(__file__).read_bytes()),
        "dependencies": ["Python 3 standard library only"]
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--receipt", type=Path)
    args = parser.parse_args()
    result = review()
    rendered = json.dumps(result, indent=2) + "\n"
    if args.receipt:
        args.receipt.write_text(rendered, encoding="utf-8")
    else:
        print(rendered, end="")
