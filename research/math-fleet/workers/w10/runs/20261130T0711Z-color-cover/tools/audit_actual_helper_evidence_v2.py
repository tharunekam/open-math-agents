"""Check immutable helper inputs, raw evidence and named Lean reports.

This is an independent byte/provenance audit. It never treats a failed
compilation, a missing report, or a forbidden axiom as a theorem acceptance.
Run with: EVIDENCE_DIR EXPECTED_REQUEST SOURCE GUARD WORKFLOW_COMMIT REPORT.
The directory must contain the exact downloaded actual-artifact.zip or artifact.zip.
Version 2 audits all pinned environment fields while recording the unpinned elan manager.
"""

from pathlib import Path, PurePosixPath
import hashlib
import json
import re
import sys
import zipfile


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def read_json(path):
    return json.loads(path.read_bytes())


assert len(sys.argv) == 7
directory, expected_request, source_file, guard_file, workflow_commit, report_file = sys.argv[1:]
root = Path(directory)
request_raw = Path(expected_request).read_bytes()
request = json.loads(request_raw)
assert request["purpose"] == "kernel_helper"
assert request["source_repository"] == "tharunekam/open-math-agents"
assert len(request["helpers"]) == 1
helper = request["helpers"][0]
prefix = helper["id"]
source = Path(source_file).read_bytes()
guard = Path(guard_file).read_bytes()
assert sha(source) == helper["source"]["sha256"]
assert blob(source) == helper["source"]["git_blob"]
assert sha(guard) == helper["guard"]["sha256"]
assert blob(guard) == helper["guard"]["git_blob"]
assert (root / "request.json").read_bytes() == request_raw
assert (root / prefix / "source.lean").read_bytes() == source
assert (root / prefix / "guard.lean").read_bytes() == guard

zip_paths = [root / name for name in ("actual-artifact.zip", "artifact.zip") if (root / name).is_file()]
assert zip_paths
zip_raw = zip_paths[0].read_bytes()
assert all(path.read_bytes() == zip_raw for path in zip_paths)
with zipfile.ZipFile(zip_paths[0]) as archive:
    names = archive.namelist()
    assert len(names) == len(set(names))
    for name in names:
        path = PurePosixPath(name)
        assert not path.is_absolute() and ".." not in path.parts
        assert archive.read(name) == (root / name).read_bytes()
manifest = (root / "SHA256SUMS").read_bytes()
entries = []
for line in manifest.decode().splitlines():
    digest, name = line.split("  ", 1)
    assert re.fullmatch(r"[0-9a-f]{64}", digest)
    path = PurePosixPath(name)
    assert not path.is_absolute() and ".." not in path.parts
    assert digest == sha((root / name).read_bytes())
    entries.append(name)
assert len(entries) == len(set(entries))
assert set(entries) == set(names) - {"SHA256SUMS"}

pins = {
    "formal_conjectures_repository": "google-deepmind/formal-conjectures",
    "formal_conjectures_commit": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
    "mathlib_commit": "0df444a360eaa60ab8c11dca51a86af692955474",
    "lean_toolchain": "leanprover/lean4:v4.33.1",
    "lean_commit": "819816b2e0a3bf405af45ae5c7af2491d8f5bee6",
}
semantic = {"pins": pins, "helpers": [{
    "declarations": helper["declarations"],
    "source": {key: helper["source"][key] for key in ("path", "sha256")},
    "guard": {key: helper["guard"][key] for key in ("path", "sha256")},
}]}
key = sha(json.dumps(semantic, sort_keys=True, separators=(",", ":")).encode())
names_expected = [name for pair in helper["declarations"]
                  for name in (pair["name"], pair["guard_name"])]
audit = ("\n".join("#print axioms _root_." + name for name in names_expected) + "\n").encode()
assembled = source + b"\n\n" + guard + b"\n\n" + audit
assert (root / prefix / "audit.lean").read_bytes() == audit
assert (root / prefix / "assembled.lean").read_bytes() == assembled
provenance = read_json(root / "provenance.json")
assert provenance["pins"] == pins
assert provenance["verification_key"] == key
assert provenance["workflow_sha256"] == "1119fcb0d5ad50b13c6bba44db934475b13ef75126750b830930223e2584072f"
assert provenance["adapter_sha256"] == "e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf"
assert provenance["inputs"] == [{**helper, "assembled_sha256": sha(assembled)}]
env = (root / "environment.json").read_bytes()
assert (root / "environment-after.json").read_bytes() == env
environment = json.loads(env)
expected_packages = {
    "Cli": "6130a47896ce867c6a4a55373441e59e565bad0f",
    "LeanSearchClient": "5f4d51b81cbd3f6b32b156bfad9056621a040404",
    "Qq": "92c15be17b7caf78c2ad767ec40f89052d908d81",
    "aesop": "3448c0bcc5ce01b2d1546e483ec3620e32df3d0e",
    "batteries": "4488d40d070b9700d4d5a6aa342f0d40c31b2a2d",
    "importGraph": "16f02aa7642864af59f1ff0e384a015994db9118",
    "mathlib": pins["mathlib_commit"],
    "plausible": "b7eb3304aeae834b12dda98993a37f6a41f6f0bb",
    "proofwidgets": "4be2e3d5087eeb272cf5a8853b8f9dd025ef5957",
}
assert set(environment) == {"fc_manifest_sha256", "packages", "pins", "versions"}
assert environment["pins"] == pins
assert environment["packages"] == expected_packages
assert environment["fc_manifest_sha256"] == "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9"
versions = environment["versions"]
assert set(versions) == {"elan", "lake", "lean"}
assert versions["lake"] == "Lake version 5.0.0-src+819816b (Lean version 4.33.1)"
assert versions["lean"] == "Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)"
assert isinstance(versions["elan"], str) and versions["elan"].startswith("elan ")
assert sha((root / "elan-init.sh").read_bytes()) == "a620ff1641616222c8d37c54845492004bb84d6877cdbc944dd65c1aa685bf53"

invocation = read_json(root / prefix / "invocation.json")
expected_cwd = "/home/runner/work/open-math-agents/open-math-agents/fc"
assert invocation["cwd"] == expected_cwd
assert invocation["argv"] == [
    "/home/runner/work/open-math-agents/open-math-agents/.elan/bin/lake",
    "env", "lean",
    "/home/runner/work/open-math-agents/open-math-agents/helper-evidence/" + prefix + "/assembled.lean",
]
assert invocation["timeout_seconds"] == 600
result = read_json(root / "result.json")
assert result["workflow_commit"] == workflow_commit
assert result["verification_key"] == key
assert result["purpose"] == "kernel_helper"
assert result["official_checked"] is False and result["catalog_acceptance"] is False
assert len(result["helpers"]) == 1
actual = result["helpers"][0]
assert actual["id"] == prefix
assert actual["declarations"] == helper["declarations"]
assert actual["assembled_sha256"] == sha(assembled)
assert actual["compiler_exit_code"] == invocation["exit_code"]
log_raw = (root / prefix / "compile.log").read_bytes()
log = log_raw.decode()
reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log)
assert [name for name, axioms in reports] == names_expected
allowed = {"propext", "Classical.choice", "Quot.sound"}
parsed_reports = [{"name": name, "axioms": [a.strip() for a in axioms.split(",") if a.strip()]}
                  for name, axioms in reports]
tainted = [r for r in parsed_reports if not set(r["axioms"]) <= allowed]
errors = re.findall(r"assembled\.lean:(\d+):(\d+): error: ([^\n]+)", log)
accepted = invocation["exit_code"] == 0 and not invocation["timed_out"] and not errors and not tainted
assert (result["status"] == "kernel_checked") == accepted
assert (actual["status"] == "kernel_checked") == accepted
validation = read_json(root / "validation.json")
assert validation["status"] == "validated"
assert validation["changed_paths"] == ["research/math-fleet/helper-verifier/request.json"]
assert validation["request_sha256"] == sha(request_raw)
assert validation["verification_key"] == key
assert validation["workflow_commit"] == workflow_commit
assert str(validation["run_id"]) == str(result["run_id"])
if accepted:
    axioms = read_json(root / prefix / "axioms.json")
    assert set(axioms) == set(names_expected)
    assert actual["axioms"] == axioms
    for report in parsed_reports:
        entry = axioms[report["name"]]
        assert entry["axioms"] == sorted(set(report["axioms"]))
        assert entry["actual_report"] in log
summary = {
    "status": result["status"], "raw_evidence_integrity_pass": True,
    "run_id": result["run_id"], "workflow_commit": workflow_commit,
    "artifact_zip_sha256": sha(zip_raw), "artifact_zip_bytes": len(zip_raw),
    "manifest_entries_verified": len(entries), "artifact_files_preserved": len(names),
    "exact_request_source_guard_audit_assembly_bindings_verified": True,
    "within_run_environment_bytes_unchanged": True,
    "pinned_lean_lake_manifest_and_all_nine_packages_verified": True,
    "environment_sha256": sha(env), "elan_manager_version": versions["elan"],
    "elan_manager_version_is_recorded_not_pinned_by_driver": True,
    "elan_installer_script_sha256": sha((root / "elan-init.sh").read_bytes()),
    "request_sha256": sha(request_raw), "verification_key": key,
    "source_sha256": sha(source), "guard_sha256": sha(guard),
    "audit_sha256": sha(audit), "assembled_sha256": sha(assembled),
    "manifest_sha256": sha(manifest), "compile_log_sha256": sha(log_raw),
    "result_sha256": sha((root / "result.json").read_bytes()),
    "compiler_exit_code": invocation["exit_code"], "timed_out": invocation["timed_out"],
    "actual_named_reports": len(reports), "tainted_reports": tainted,
    "errors": [{"line": int(line), "column": int(column), "diagnostic": message}
               for line, column, message in errors],
    "accepted_new_pairs": len(helper["declarations"]) if accepted else 0,
    "official_checked": False, "catalog_acceptance": False,
    "R2_H2_solved": False,
}
Path(report_file).write_bytes((json.dumps(summary, indent=2) + "\n").encode())
print(json.dumps(summary))
