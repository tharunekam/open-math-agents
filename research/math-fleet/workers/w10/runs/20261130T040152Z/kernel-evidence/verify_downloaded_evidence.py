"""Read-only, independent consumer check of the fixed helper verifier's evidence."""
import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import stat
import zipfile


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        assert key not in result, ("duplicate JSON key", key)
        result[key] = value
    return result


def parse(raw):
    return json.loads(raw, object_pairs_hook=unique_object)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--zip", required=True)
    parser.add_argument("--sha256", required=True)
    parser.add_argument("--request", required=True)
    parser.add_argument("--workflow-commit", required=True)
    parser.add_argument("--run-id", required=True)
    parser.add_argument("--baseline-environment", required=True)
    parser.add_argument("--output", required=True)
    args = parser.parse_args()
    archive = Path(args.zip).read_bytes()
    assert digest(archive) == args.sha256, "artifact digest differs from GitHub metadata"
    out = Path(args.output)
    out.mkdir(parents=True, exist_ok=True)
    contents = {}
    with zipfile.ZipFile(args.zip) as z:
        assert sum(i.file_size for i in z.infolist()) <= 20_000_000
        for info in z.infolist():
            path = PurePosixPath(info.filename)
            assert not path.is_absolute() and ".." not in path.parts
            assert str(path) == info.filename.rstrip("/")
            assert not stat.S_ISLNK(info.external_attr >> 16)
            if info.is_dir():
                continue
            assert info.filename not in contents
            contents[info.filename] = z.read(info)
    sums = {}
    for line in contents["SHA256SUMS"].decode().splitlines():
        checksum, name = line.split("  ", 1)
        assert name not in sums and re.fullmatch("[0-9a-f]{64}", checksum)
        sums[name] = checksum
    assert set(sums) == set(contents) - {"SHA256SUMS"}
    assert all(digest(contents[name]) == checksum for name, checksum in sums.items())
    expected_request = Path(args.request).read_bytes()
    assert contents["request.json"] == expected_request
    request = parse(expected_request)
    assert request["source_repository"] == "tharunekam/open-math-agents"
    assert request["purpose"] == "kernel_helper"
    validation = parse(contents["validation.json"])
    provenance = parse(contents["provenance.json"])
    result = parse(contents["result.json"])
    baseline = parse(Path(args.baseline_environment).read_bytes())
    before = parse(contents["environment.json"])
    assert before == parse(contents["environment-after.json"]) == baseline
    assert before["pins"]["lean_commit"] == "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
    assert before["pins"]["lean_commit"] in before["versions"]["lean"]
    assert before["packages"]["mathlib"] == "0df444a360eaa60ab8c11dca51a86af692955474"
    assert provenance["pins"] == before["pins"]
    assert provenance["adapter_sha256"] == "e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf"
    assert provenance["workflow_sha256"] == "1119fcb0d5ad50b13c6bba44db934475b13ef75126750b830930223e2584072f"
    assert provenance["purpose"] == "kernel_helper"
    key_helpers = [
        {"declarations": h["declarations"], **{
            role: {k: h[role][k] for k in ("path", "sha256")} for role in ("source", "guard")
        }} for h in request["helpers"]
    ]
    key = digest(json.dumps({"pins": before["pins"], "helpers": key_helpers},
                            sort_keys=True, separators=(",", ":")).encode())
    assert validation["request_sha256"] == digest(expected_request)
    assert validation["status"] == "validated"
    for record in (validation, result):
        assert record["workflow_commit"] == args.workflow_commit
        assert record["run_id"] == args.run_id
        assert record["run_attempt"] == "1"
        assert record["verification_key"] == key
    assert provenance["verification_key"] == key
    assert result["official_checked"] is False and result["catalog_acceptance"] is False
    assert result["purpose"] == "kernel_helper"
    assert [r["id"] for r in result["helpers"]] == [h["id"] for h in request["helpers"]]
    entries, outcomes = [], []
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for helper, verdict in zip(request["helpers"], result["helpers"]):
        prefix = helper["id"] + "/"
        for role in ("source", "guard"):
            raw = contents[prefix + role + ".lean"]
            assert digest(raw) == helper[role]["sha256"]
            assert blob(raw) == helper[role]["git_blob"]
            assert helper[role]["path"].startswith("research/math-fleet/workers/")
        names = [d[k] for d in helper["declarations"] for k in ("name", "guard_name")]
        audit = ("\n".join("#print axioms _root_." + name for name in names) + "\n").encode()
        assembled = contents[prefix + "source.lean"] + b"\n\n" + contents[prefix + "guard.lean"] + b"\n\n" + audit
        assert contents[prefix + "audit.lean"] == audit
        assert contents[prefix + "assembled.lean"] == assembled
        assert verdict["assembled_sha256"] == digest(assembled)
        assert verdict["declarations"] == helper["declarations"]
        entries.append({k: helper[k] for k in ("id", "source", "guard", "declarations")} |
                       {"assembled_sha256": digest(assembled)})
        invocation = parse(contents[prefix + "invocation.json"])
        runner = "/home/runner/work/open-math-agents/open-math-agents"
        assert invocation["argv"] == [runner + "/.elan/bin/lake", "env", "lean",
                                      runner + "/helper-evidence/" + prefix + "assembled.lean"]
        assert invocation["cwd"] == runner + "/fc"
        assert invocation["timeout_seconds"] == 600
        assert verdict["compiler_exit_code"] == invocation["exit_code"]
        log = contents[prefix + "compile.log"].decode()
        outcome = {"id": helper["id"], "status": verdict["status"],
                   "compiler_exit_code": invocation["exit_code"],
                   "source_declarations": len(helper["declarations"])}
        if verdict["status"] == "kernel_checked":
            assert invocation["exit_code"] == 0 and invocation["timed_out"] is False
            assert "sorryAx" not in log and not re.search(r"(?m)^.*:\d+:\d+: error:", log)
            reports = {}
            for match in re.finditer(r"(?m)^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$", log):
                name = match[1]
                assert name not in reports
                axioms = sorted(a.strip() for a in (match[2] or "").split(",") if a.strip())
                assert set(axioms) <= allowed
                reports[name] = axioms
            assert set(reports) == set(names)
            assert {n: a["axioms"] for n, a in verdict["axioms"].items()} == reports
            assert parse(contents[prefix + "axioms.json"]) == verdict["axioms"]
            outcome["verified_source_and_guard_axiom_reports"] = len(reports)
        else:
            assert invocation["exit_code"] != 0 or invocation["timed_out"]
            outcome["diagnostics"] = [line for line in log.splitlines() if ": error:" in line]
        outcomes.append(outcome)
    assert provenance["inputs"] == entries
    assert (result["status"] == "kernel_checked") == all(x["status"] == "kernel_checked" for x in outcomes)
    for name, raw in contents.items():
        path = out / "unpacked" / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
    record = {
        "schema_version": 1, "reviewer_role": "independent_evidence_consumer",
        "artifact_sha256": args.sha256, "workflow_commit": args.workflow_commit,
        "run_id": args.run_id, "verification_key": key,
        "manifest_files_verified": len(sums), "request_bytes_verified": True,
        "exact_input_blobs_and_assembled_bytes_verified": True,
        "runtime_and_all_dependency_identities_unchanged": True,
        "runtime": before["versions"], "helpers": outcomes,
        "new_source_declarations_kernel_checked": sum(x["source_declarations"] for x in outcomes if x["status"] == "kernel_checked"),
        "catalogue_closures": 0, "official_checker_run": False,
    }
    (out / "READBACK_VERIFICATION.json").write_text(json.dumps(record, indent=2) + "\n")
    print(json.dumps(record))


if __name__ == "__main__":
    main()
