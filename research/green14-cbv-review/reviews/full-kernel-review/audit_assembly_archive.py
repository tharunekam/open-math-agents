"""Authenticate the final ZIP in memory, retain small evidence, and audit exact H1 assembly."""
import datetime
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import re
import stat
import sys
import urllib.request
import zipfile

ROOT = Path(__file__).resolve().parent
TARGET = "OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1.H1"
HEAD = "8afe98ba8bb11677423b6ebf3de8a5b2ab9ded1f"
FLAGS = ["lake", "env", "lean", "-j1", "-DElab.async=false", "-M10000"]
GUARD = (f"import Green15H1.Main\n\n#check (_root_.OMA.solution : _root_.{TARGET})\n"
         "#print axioms _root_.OMA.solution\n").encode()
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def fp(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}


def unique_keys(items):
    result = {}
    for key, value in items:
        assert key not in result, f"duplicate JSON key: {key}"
        result[key] = value
    return result


def actual_report(contents, need_type):
    log = contents.decode("utf-8")
    assert not re.search(r"(?im)\berror:|\bsorryAx\b|\buses ['`]sorry['`]", log)
    if need_type:
        assert len(re.findall(r"(?m)^OMA\.solution\s*:\s*" + re.escape(TARGET) + r"\s*$", log)) == 1
    reports = list(re.finditer(r"(?m)^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$", log))
    assert len(reports) == 1 and reports[0].group(1) == "OMA.solution"
    names = [name.strip() for name in (reports[0].group(2) or "").split(",") if name.strip()]
    assert len(names) == len(set(names)) and set(names) <= ALLOWED
    return sorted(names)


def main():
    request = json.load(sys.stdin)
    meta = request["artifact"]
    assert meta["name"] == "green14-exact-H1-result" and meta["size_in_bytes"] < 10_000_000
    assert meta["workflow_run"]["id"] == 46362408453 and meta["workflow_run"]["head_sha"] == HEAD
    with urllib.request.urlopen(request["download_url"], timeout=45) as response:
        data = response.read(meta["size_in_bytes"] + 1)
    archive_fp = fp(data)
    assert archive_fp["bytes"] == meta["size_in_bytes"]
    assert "sha256:" + archive_fp["sha256"] == meta["digest"]
    archive = zipfile.ZipFile(io.BytesIO(data))
    infos = archive.infolist()
    assert len(infos) == len({entry.filename for entry in infos})
    assert sum(entry.file_size for entry in infos) < 50_000_000
    for entry in infos:
        path = PurePosixPath(entry.filename)
        assert not path.is_absolute() and ".." not in path.parts and "\\" not in entry.filename
        assert not stat.S_ISLNK(entry.external_attr >> 16)
    output = ROOT / "assembly"
    output.mkdir(exist_ok=True)
    raw = {}
    objects = {}
    for entry in infos:
        if re.fullmatch(r"objects/Main\.olean(?:\.[A-Za-z0-9_-]+)*", entry.filename):
            objects[PurePosixPath(entry.filename).name] = fp(archive.read(entry))
        elif entry.filename in {"result.json", "Green15VerifiedGuard.lean", "logs/Main.log", "logs/ImportGuard.log"}:
            assert entry.file_size < 1_000_000
            contents = archive.read(entry)
            raw[entry.filename] = contents
            target = output / entry.filename
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(contents)
        else:
            raise AssertionError(f"unexpected final artifact member: {entry.filename}")
    envelope = {"artifact": {"id": meta["id"], "name": meta["name"], **archive_fp,
                             "api_digest_verified": True, "workflow_run": meta["workflow_run"]},
                "object_fingerprints_computed_in_memory": objects,
                "retained_small_members": {name: fp(contents) for name, contents in raw.items()},
                "zip_or_objects_retained": False}
    (output / "artifact_integrity.json").write_text(json.dumps(envelope, indent=2, sort_keys=True) + "\n")
    (output / "audit_request_template.json").write_text(json.dumps({k: v for k, v in request.items() if k != "download_url"}, indent=2, sort_keys=True) + "\n")
    assert set(raw) == {"result.json", "Green15VerifiedGuard.lean", "logs/Main.log", "logs/ImportGuard.log"}
    result = json.loads(raw["result.json"], object_pairs_hook=unique_keys)
    manifest_bytes = (ROOT / "foundation" / "manifest.json").read_bytes()
    assert fp(manifest_bytes)["sha256"] == "2ae0a6a2f1c3faff9373d653b8ef078cb6508d5aedd63913979adcfc2e462f80"
    manifest = json.loads(manifest_bytes, object_pairs_hook=unique_keys)
    coverage = json.loads((ROOT / "all_cuts_audit.json").read_bytes())
    assert result["schema"] == "green14-modular-assembly-v1"
    assert result["provenance"] == coverage["provenance"]
    assert result["verified_cut_ids"] == coverage["verified_cut_ids"] == manifest["all_cut_ids"]
    assert len(result["verified_cut_ids"]) == len(set(result["verified_cut_ids"])) == 215
    assert result["common_objects"] == coverage["common_objects"]
    receipts = [fp((ROOT / "batches" / f"batch-{batch:02d}" / "receipt.json").read_bytes())["sha256"] for batch in range(16)]
    assert result["receipt_sha256"] == receipts
    assert result["main_source"] == manifest["files"]["Main"]
    assert result["main_source"] == {"bytes": 41128, "sha256": "95ac2f58f70a52fc53d75413489bc6a47bf3464b6b3cb2c03467b2d251af1b61"}
    assert result["main_objects"] == objects and "Main.olean" in objects
    assert raw["Green15VerifiedGuard.lean"] == GUARD and result["guard_source"] == fp(GUARD)
    assert result["declaration"] == "OMA.solution" and result["target"] == TARGET
    assert result["kernel_verified_H1"] is True and result["official_acceptance"] is False
    assert coverage["all_16_batch_artifact_digests_verified"] and coverage["all_215_actual_named_type_and_axiom_reports_pass"]
    assert len(request["stdout_rows"]) == 2
    actual = {}
    for index, (key, log_name, need_type) in enumerate([
            ("main_check", "logs/Main.log", False), ("import_guard", "logs/ImportGuard.log", True)]):
        check = result[key]
        assert check["exit_code"] == request["stdout_rows"][index]["exit"] == 0
        assert check["elapsed_seconds"] == request["stdout_rows"][index]["wall_s"]
        assert check["timeout_seconds"] == 1800 and 0 <= check["elapsed_seconds"] < 1800
        assert check["log"] == fp(raw[log_name])
        assert check["axioms"] == actual_report(raw[log_name], need_type)
        if key == "main_check":
            assert check["command"] == FLAGS + ["-o", ".lake/build/lib/lean/Green15H1/Main.olean", "Green15H1/Main.lean"]
        else:
            assert check["command"][:6] == FLAGS and len(check["command"]) == 7
            assert re.fullmatch(r"green14-import-[A-Za-z0-9_-]+/Green15VerifiedGuard\.lean", check["command"][6])
        actual[key] = {"exit_code": 0, "wall_seconds": check["elapsed_seconds"], "actual_axioms": check["axioms"], "log": check["log"]}
    audit = {"schema": "independent-green14-final-assembly-audit-v1", "reviewer": "/root/repo_triage",
             "observed_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
             "run_id": 46362408453, "job_id": request["job_id"], "head": HEAD,
             "artifact": envelope["artifact"], "provenance": result["provenance"],
             "all_215_cut_ids_and_16_receipt_hashes_match_independent_audits": True,
             "common_object_matches_authenticated_foundation": True,
             "main_source_matches_authenticated_foundation_and_prior_reconstruction": result["main_source"],
             "main_objects_independently_hashed_in_memory": objects,
             "fresh_import_guard_exact_bytes": fp(GUARD), "fresh_import_printed_type": "OMA.solution : " + TARGET,
             "actual_checks": actual, "kernel_verified_H1": True, "official_acceptance": False,
             "scope": "The existing registered H1 leaf is closed by the authenticated modular kernel certificate with 215 checked cuts and an exact fresh-import target guard. This is not ordinary one-file official acceptance or a claim about the whole Green14 parent problem.",
             "no_new_local_lean_run": True, "no_zip_objects_or_large_sources_retained": True}
    path = output / "independent_audit.json"
    path.write_text(json.dumps(audit, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"path": str(path), "sha256": fp(path.read_bytes())["sha256"], "kernel_verified_H1": True, "official_acceptance": False, "actual_checks": actual}))


if __name__ == "__main__":
    main()
