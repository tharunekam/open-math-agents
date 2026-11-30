"""Digest-authenticate a finite-job ZIP in memory and audit its actual frozen checker result."""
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
HOSTED = ROOT.parent.parent / "continuation_hosted" / "research/continuation-proof-review"
HEAD = "29295efc39dfda3a54f5508f48629fef2c1f7b51"


def fp(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def unique_keys(pairs):
    result = {}
    for key, value in pairs:
        assert key not in result, f"duplicate JSON key: {key}"
        result[key] = value
    return result


def main():
    request = json.load(sys.stdin)
    meta, target, job = request["artifact"], request["target"], request["job"]
    manifest_bytes = (HOSTED / "finite/inputs.json").read_bytes()
    assert hashlib.sha256(manifest_bytes).hexdigest() == "8e5a6c6c503c9a841a9efc6f8ba4d23de24c0c66c89101fb8b440b8e1ba98ec4"
    manifest = json.loads(manifest_bytes, object_pairs_hook=unique_keys)
    expected = manifest["proofs"][target]
    assert meta["name"] == "finite-" + target
    assert meta["workflow_run"]["id"] == 46373481396 and meta["workflow_run"]["head_sha"] == HEAD
    assert meta["size_in_bytes"] < 3_000_000
    assert job["name"] == "finite (" + target + ")" and job["status"] == "completed"
    with urllib.request.urlopen(request["download_url"], timeout=45) as response:
        data = response.read(meta["size_in_bytes"] + 1)
    digest = hashlib.sha256(data).hexdigest()
    assert len(data) == meta["size_in_bytes"] and "sha256:" + digest == meta["digest"]
    archive = zipfile.ZipFile(io.BytesIO(data))
    infos = archive.infolist()
    assert len(infos) == len({entry.filename for entry in infos})
    assert sum(entry.file_size for entry in infos) < 5_000_000
    allowed = {target + ".lean", "checker.log", "lean-version.txt", "result.json", "verdict.json"}
    out = ROOT / target
    out.mkdir(exist_ok=True)
    raw = {}
    for entry in infos:
        path = PurePosixPath(entry.filename)
        assert not path.is_absolute() and ".." not in path.parts and "\\" not in entry.filename
        assert not stat.S_ISLNK(entry.external_attr >> 16) and entry.filename in allowed
        raw[entry.filename] = archive.read(entry)
        (out / entry.filename).write_bytes(raw[entry.filename])
    envelope = {"artifact": {"id": meta["id"], "name": meta["name"], "bytes": len(data),
                             "sha256": digest, "api_digest_verified": True,
                             "workflow_run": meta["workflow_run"]},
                "job": job, "retained_members": {name: fp(body) for name, body in raw.items()},
                "zip_retained": False}
    (out / "artifact_integrity.json").write_text(json.dumps(envelope, indent=2, sort_keys=True) + "\n")
    (out / "audit_request_template.json").write_text(json.dumps({k: v for k, v in request.items() if k != "download_url"}, indent=2, sort_keys=True) + "\n")
    receipt = json.loads(raw["result.json"], object_pairs_hook=unique_keys)
    assert receipt["format"] == "complementary-official-check-result-v1"
    assert receipt["problem"] == target and receipt["run_id"] == "46373481396" and receipt["run_head"] == HEAD
    assert receipt["proof"] == expected["proof"]
    assert receipt["manifest"] == fp(manifest_bytes)
    assert receipt["runner"] == fp((HOSTED / "run_finite.py").read_bytes())
    assert receipt["normal_pr_acceptance"] is False and receipt["parent_conjecture_proved"] is False
    assert receipt["target_claim_or_lease_created"] is False and receipt["source_mutated"] is False
    if target + ".lean" in raw:
        assert fp(raw[target + ".lean"]) == expected["proof"]
        assert raw[target + ".lean"] == (HOSTED / "finite" / (target + ".lean")).read_bytes()
    verdict = json.loads(raw["verdict.json"], object_pairs_hook=unique_keys) if "verdict.json" in raw else None
    if verdict is not None:
        assert verdict == receipt["actual_verdict"] and fp(raw["verdict.json"]) == receipt["verdict"]
    if "checker_log" in receipt:
        assert fp(raw["checker.log"]) == receipt["checker_log"]
    accepted = receipt["checker_accepted"]
    assert type(accepted) is bool
    axioms = None
    if accepted:
        assert set(raw) == allowed and receipt["inputs_verified"] is True
        assert job["conclusion"] == "success" and receipt["exit_code"] == 0
        assert receipt["command"] == ["bash", "tools/check.sh", expected["file"], "/mnt/oma/finite-result/verdict.json"]
        assert verdict["verdict"] == "accepted" and verdict["ok"] is True and verdict["type"] == "step"
        assert verdict["file"] == expected["file"] and verdict["problem"] == target
        assert verdict["target"] == expected["target"] and verdict["theorem"] == "OMA.solution"
        assert verdict["imports"] == expected["import"] and verdict["errors"] == []
        version = raw["lean-version.txt"].decode()
        assert "version 4.33.1," in version and "commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
        log = verdict["log"]
        assert not re.search(r"\bsorryAx\b|\berror:", log)
        reports = list(re.finditer(r"(?m)^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$", log))
        assert len(reports) == 1 and reports[0].group(1) == "OMA.solution"
        names = [v.strip() for v in (reports[0].group(2) or "").split(",") if v.strip()]
        assert len(names) == len(set(names)) and set(names) <= {"propext", "Classical.choice", "Quot.sound"}
        axioms = sorted(names)
        assert receipt["axioms"] == axioms
    audit = {"schema": "independent-finite-hosted-result-audit-v1", "reviewer": "/root/repo_triage",
             "observed_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
             "run_id": 46373481396, "head": HEAD, "target": target, "artifact": envelope["artifact"],
             "job": job, "proof": expected["proof"], "manifest": receipt["manifest"],
             "runner": receipt["runner"], "source_identity_matches_reviewed_candidate": target + ".lean" in raw,
             "checker_accepted": accepted, "actual_axioms": axioms,
             "exit_code": receipt.get("exit_code"), "elapsed_seconds": receipt.get("elapsed_seconds"),
             "actual_verdict": verdict, "runner_error": receipt.get("error"),
             "normal_pr_acceptance": False, "parent_conjecture_proved": False,
             "worker_or_target_claim_created": False, "no_local_lean_retest": True,
             "scope": "Existing finite H1 only. The actual unchanged checker result on this isolated branch is distinct from ordinary PR acceptance, ownership admission, or proof of the unrestricted parent."}
    path = out / "independent_audit.json"
    path.write_text(json.dumps(audit, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"path": str(path), "sha256": fp(path.read_bytes())["sha256"], "target": target,
                      "checker_accepted": accepted, "exit_code": receipt.get("exit_code"),
                      "actual_axioms": axioms, "reason": verdict.get("reason") if verdict else receipt.get("error")}))


if __name__ == "__main__":
    main()
