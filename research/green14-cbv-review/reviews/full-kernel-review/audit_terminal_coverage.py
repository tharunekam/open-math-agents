"""Reconcile the sixteen independently audited batch packets with the pinned manifest."""
import datetime
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    manifest_path = ROOT / "foundation" / "manifest.json"
    map_path = ROOT / "foundation" / "cut-source-guard-map.json"
    assert digest(manifest_path) == "2ae0a6a2f1c3faff9373d653b8ef078cb6508d5aedd63913979adcfc2e462f80"
    assert digest(map_path) == "2f39868e523efb4a8ff59018a54b40c2ca9b39cd97ebd43edcb497b8d8c68a54"
    manifest = json.loads(manifest_path.read_bytes())
    source_map = json.loads(map_path.read_bytes())
    summaries, cuts, provenance = [], [], None
    raw_evidence_bytes = 0
    for batch in range(16):
        folder = ROOT / "batches" / f"batch-{batch:02d}"
        audit_path, receipt_path = folder / "independent_audit.json", folder / "receipt.json"
        audit, receipt = [json.loads(path.read_bytes()) for path in (audit_path, receipt_path)]
        assert audit["batch"] == receipt["batch"] == batch
        assert audit["receipt"]["sha256"] == digest(receipt_path)
        assert audit["receipt"]["bytes"] == receipt_path.stat().st_size
        assert audit["cut_ids"] == receipt["cut_ids"] == manifest["batches"][batch]
        assert audit["cut_count"] == len(receipt["entries"]) == len(audit["checked_entries"])
        assert audit["artifact"]["api_digest_verified"]
        assert audit["all_actual_type_and_axiom_reports_pass"]
        assert audit["all_object_fingerprints_verified_in_memory"]
        assert audit["receipt_stdout_exits_and_timings_agree"]
        assert audit["provenance"] == receipt["provenance"]
        if provenance is None:
            provenance = receipt["provenance"]
        assert receipt["provenance"] == provenance
        assert receipt["common_objects"] == source_map["common_objects"]
        for entry, checked in zip(receipt["entries"], audit["checked_entries"], strict=True):
            cut = entry["cut"]
            assert cut == checked["cut"]
            source_pair = source_map["cuts"][str(cut)]
            assert source_pair["batch"] == batch
            for key in ("source", "guarded_source"):
                assert entry[key] == checked[key] == source_pair[key]
            assert entry["source"] == manifest["files"][source_pair["module"]]
            assert entry["verification"]["exit_code"] == checked["exit_code"] == 0
            assert entry["verification"]["axioms"] == checked["actual_axioms"]
            assert set(checked["actual_axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}
            assert entry["objects"] == checked["objects_digest_verified_in_memory"]
            log_path = folder / "logs" / f"Cut{cut:03d}.log"
            assert digest(log_path) == entry["verification"]["log"]["sha256"] == checked["log"]["sha256"]
            assert log_path.stat().st_size == checked["log"]["bytes"]
            cuts.append(cut)
        raw_evidence_bytes += audit["retained_bytes"]
        summaries.append({"batch": batch, "job_id": audit["job_id"], "cut_count": audit["cut_count"],
                          "artifact": audit["artifact"], "receipt_sha256": digest(receipt_path),
                          "independent_audit_sha256": digest(audit_path)})
    assert len(cuts) == len(set(cuts)) == 215
    assert sorted(cuts) == manifest["all_cut_ids"]
    assert provenance["run_id"] == "46362408453"
    assert provenance["run_head"] == "8afe98ba8bb11677423b6ebf3de8a5b2ab9ded1f"
    result = {
        "schema": "independent-green14-complete-terminal-audit-v1",
        "observed_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "reviewer": "/root/repo_triage",
        "provenance": provenance,
        "all_16_batch_artifact_digests_verified": True,
        "all_215_cuts_exactly_once": True,
        "all_215_source_and_guard_pairs_match_authenticated_foundation": True,
        "all_215_compiler_exits_zero": True,
        "all_215_actual_named_type_and_axiom_reports_pass": True,
        "all_215_log_and_object_fingerprints_verified": True,
        "allowed_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "verified_cut_ids": sorted(cuts),
        "batches": summaries,
        "manifest_sha256": digest(manifest_path),
        "source_guard_map_sha256": digest(map_path),
        "common_objects": source_map["common_objects"],
        "foundation_independent_audit_sha256": digest(ROOT / "foundation" / "independent_audit.json"),
        "batch_audit_script_sha256": digest(ROOT / "audit_batch_archive.py"),
        "coverage_audit_script_sha256": digest(Path(__file__)),
        "retained_batch_raw_receipt_and_log_bytes": raw_evidence_bytes,
        "kernel_verified_H1": False,
        "official_acceptance": False,
        "scope": "All terminal Closed cutState facts are independently authenticated. This checkpoint does not yet assert the full Main theorem: final assembly and fresh exact-target import guard remain separate requirements.",
        "no_new_local_lean_run": True,
        "no_zip_objects_or_large_source_files_retained": True,
    }
    output = ROOT / "all_cuts_audit.json"
    output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"path": str(output), "sha256": digest(output), "cut_count": len(cuts), "batch_count": 16}))


if __name__ == "__main__":
    main()
