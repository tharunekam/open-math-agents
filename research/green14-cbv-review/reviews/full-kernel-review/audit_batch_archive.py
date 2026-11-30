"""Independent, memory-only ZIP audit. Retains only receipts and compiler logs."""
import datetime
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import sys
import urllib.request
import zipfile

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PROVENANCE = {
    "manifest_sha256": "2ae0a6a2f1c3faff9373d653b8ef078cb6508d5aedd63913979adcfc2e462f80",
    "namespace": "OMA.Green15H1Cert",
    "pilot_head": "cf6e3f21a82369208117061cfe3a7ad8d17f8131",
    "pilot_run": "46360528950",
    "run_head": "8afe98ba8bb11677423b6ebf3de8a5b2ab9ded1f",
    "run_id": "46362408453",
    "runner_sha256": "188f01ef6bb19ba659912509235b7eab0a3ccc06b0395a94acc628c520f8b4e4",
    "target": "OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1.H1",
}
COMMON = {"Common.olean": {"bytes": 2362152, "sha256": "95fa8c98ec12aab5fc6b72b8db83b72ce3a9511d39fa5ba1d53de5fe2580c0cb"}}


def unique_keys(items):
    result = {}
    for key, value in items:
        assert key not in result, f"duplicate JSON key: {key}"
        result[key] = value
    return result


def fp(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}


def main():
    request = json.load(sys.stdin)
    manifest_bytes = (ROOT / "foundation" / "manifest.json").read_bytes()
    assert fp(manifest_bytes)["sha256"] == PROVENANCE["manifest_sha256"]
    manifest = json.loads(manifest_bytes, object_pairs_hook=unique_keys)
    map_bytes = (ROOT / "foundation" / "cut-source-guard-map.json").read_bytes()
    assert fp(map_bytes)["sha256"] == "2f39868e523efb4a8ff59018a54b40c2ca9b39cd97ebd43edcb497b8d8c68a54"
    source_map = json.loads(map_bytes, object_pairs_hook=unique_keys)
    assert source_map["common_objects"] == COMMON
    for field in ("manifest_sha256", "namespace", "run_head", "run_id", "target"):
        assert source_map[field] == PROVENANCE[field]
    meta = request["artifact"]
    batch = int(meta["name"].removeprefix("batch-"))
    assert 0 <= batch < 16 and meta["size_in_bytes"] < 8_000_000
    assert meta["workflow_run"]["id"] == int(PROVENANCE["run_id"])
    assert meta["workflow_run"]["head_sha"] == PROVENANCE["run_head"]
    with urllib.request.urlopen(request["download_url"], timeout=45) as response:
        data = response.read(meta["size_in_bytes"] + 1)
    archive_fp = fp(data)
    assert archive_fp["bytes"] == meta["size_in_bytes"]
    assert "sha256:" + archive_fp["sha256"] == meta["digest"]
    archive = zipfile.ZipFile(io.BytesIO(data))
    infos = archive.infolist()
    names = [info.filename for info in infos]
    assert len(set(names)) == len(names)
    assert sum(info.file_size for info in infos) < 100_000_000
    for info in infos:
        name = PurePosixPath(info.filename)
        assert not name.is_absolute() and ".." not in name.parts and "\\" not in info.filename
        assert not stat.S_ISLNK(info.external_attr >> 16)
    receipt_bytes = archive.read("receipt.json")
    receipt = json.loads(receipt_bytes, object_pairs_hook=unique_keys)
    assert set(receipt) == {"schema", "batch", "provenance", "common_objects", "cut_ids", "entries"}
    assert receipt["schema"] == "green14-kernel-batch-v1" and receipt["batch"] == batch
    assert receipt["provenance"] == PROVENANCE
    assert receipt["common_objects"] == COMMON
    cut_ids = receipt["cut_ids"]
    assert cut_ids == manifest["batches"][batch]
    assert len(cut_ids) == len(set(cut_ids)) and all(type(cut) is int for cut in cut_ids)
    assert [entry["cut"] for entry in receipt["entries"]] == cut_ids
    assert cut_ids == [row["cut"] for row in request["stdout_rows"]]
    stdout = {row["cut"]: row for row in request["stdout_rows"]}
    expected_names = {"receipt.json"}
    retained = {"receipt.json": receipt_bytes}
    audited = []
    for entry in receipt["entries"]:
        cut = entry["cut"]
        stem = f"Cut{cut:03d}"
        decl = f"OMA.Green15H1Cert.{stem}.verified"
        source_pair = source_map["cuts"][str(cut)]
        assert source_pair["batch"] == batch and source_pair["module"] == stem
        assert entry["source"] == manifest["files"][stem] == source_pair["source"]
        assert entry["guarded_source"] == source_pair["guarded_source"]
        verification = entry["verification"]
        command = ["lake", "env", "lean", "-j1", "-DElab.async=false", "-M10000", "-o",
                   f".lake/build/lib/lean/Green15H1/{stem}.olean", f"Green15H1/{stem}.lean"]
        assert verification["command"] == command and verification["timeout_seconds"] == 1800
        assert verification["exit_code"] == 0 and stdout[cut]["exit"] == 0
        assert verification["elapsed_seconds"] == stdout[cut]["wall_s"]
        assert 0 <= verification["elapsed_seconds"] < 1800
        assert datetime.datetime.fromisoformat(verification["finished_utc"]) >= datetime.datetime.fromisoformat(verification["started_utc"])
        log_name = f"logs/{stem}.log"
        log_bytes = archive.read(log_name)
        assert fp(log_bytes) == verification["log"]
        log = log_bytes.decode("utf-8")
        assert not re.search(r"(?im)\berror:|\bsorryAx\b|\buses ['`]sorry['`]", log)
        guard = f"{decl} : OMA.Green15H1Cert.Closed OMA.Green15H1Cert.cutState{cut}"
        assert len(re.findall(r"(?m)^" + re.escape(guard) + r"\s*$", log)) == 1
        reports = list(re.finditer(r"(?m)^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$", log))
        assert len(reports) == 1 and reports[0].group(1) == decl
        axioms = [name.strip() for name in (reports[0].group(2) or "").split(",") if name.strip()]
        assert len(axioms) == len(set(axioms)) and set(axioms) <= ALLOWED
        assert sorted(axioms) == verification["axioms"]
        assert stem + ".olean" in entry["objects"]
        for name, fingerprint in entry["objects"].items():
            assert re.fullmatch(re.escape(stem) + r"\.olean(?:\.[A-Za-z0-9_-]+)*", name)
            object_name = "objects/" + name
            object_bytes = archive.read(object_name)
            assert fp(object_bytes) == fingerprint and len(object_bytes) > 0
            del object_bytes
            expected_names.add(object_name)
        for kind in ("source", "guarded_source"):
            assert type(entry[kind]["bytes"]) is int and entry[kind]["bytes"] > 0
            assert re.fullmatch(r"[0-9a-f]{64}", entry[kind]["sha256"])
        expected_names.add(log_name)
        retained[log_name] = log_bytes
        audited.append({"cut": cut, "exit_code": 0, "wall_seconds": verification["elapsed_seconds"],
                        "root_type_guard": guard, "actual_axioms": sorted(axioms), "log": fp(log_bytes),
                        "source": entry["source"], "guarded_source": entry["guarded_source"],
                        "objects_digest_verified_in_memory": entry["objects"]})
    assert set(names) == expected_names
    assert shutil.disk_usage(ROOT).free > 32 * 1024 * 1024, "low space: refusing local writes"
    output = ROOT / "batches" / f"batch-{batch:02d}"
    output.mkdir(parents=True, exist_ok=True)
    for name, contents in retained.items():
        target = output / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(contents)
    public_request = {key: value for key, value in request.items() if key != "download_url"}
    (output / "audit_request_template.json").write_text(json.dumps(public_request, sort_keys=True, indent=2) + "\n")
    audit = {
        "schema": "independent-green14-batch-artifact-audit-v1",
        "reviewer": "/root/repo_triage",
        "observed_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "batch": batch,
        "job_id": request["job_id"],
        "artifact": {"id": meta["id"], "name": meta["name"], **archive_fp, "api_digest_verified": True},
        "provenance": PROVENANCE,
        "common_objects_receipt": COMMON,
        "receipt": fp(receipt_bytes),
        "cut_ids": cut_ids,
        "cut_count": len(cut_ids),
        "all_actual_type_and_axiom_reports_pass": True,
        "all_object_fingerprints_verified_in_memory": True,
        "receipt_stdout_exits_and_timings_agree": True,
        "checked_entries": audited,
        "all_source_and_guarded_source_fingerprints_match_authenticated_foundation": True,
        "source_guard_map": fp(map_bytes),
        "source_fidelity_scope": "Every original and guarded-source fingerprint matches the exact foundation manifest and source-plus-root-guard map independently computed from the digest-verified foundation archive. This batch audit did not regenerate sources or invoke Lean locally.",
        "zip_or_object_or_large_source_written_to_disk": False,
        "retained_bytes": sum(len(value) for value in retained.values()),
        "kernel_verified_H1": False,
        "official_acceptance": False,
        "limitation": "A completed batch proves only its listed Closed cutState terminals. The all-cuts Main theorem and fresh import guard still require final assembly. No new Lean invocation was performed by this audit."
    }
    audit_path = output / "independent_audit.json"
    audit_path.write_text(json.dumps(audit, sort_keys=True, indent=2) + "\n")
    print(json.dumps({"batch": batch, "cut_count": len(cut_ids), "actual_axiom_reports_clean": len(audited),
                      "archive_sha256": archive_fp["sha256"], "audit_path": str(audit_path),
                      "retained_bytes": audit["retained_bytes"], "free_bytes": shutil.disk_usage(ROOT).free}))


if __name__ == "__main__":
    main()
