"""Check immutable helper inputs, raw evidence and named Lean reports.

This is an independent byte/provenance audit. It never treats a failed
compilation, a missing report, or a forbidden axiom as a theorem acceptance.
Run with: EVIDENCE_DIR EXPECTED_REQUEST SOURCE GUARD WORKFLOW_COMMIT REPORT.
The directory must contain the exact downloaded actual-artifact.zip.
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

zip_raw = (root / "actual-artifact.zip").read_bytes()
with zipfile.ZipFile(root / "actual-artifact.zip") as archive:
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
assert sha(env) == "e396bfa1e16ad59b62f32b26ba94e27ae5f9f41e75628c85f9126d86e55e8568"
environment = json.loads(env)
assert environment["pins"] == pins and len(environment["packages"]) == 9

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
summary = {
    "status": result["status"], "raw_evidence_integrity_pass": True,
    "run_id": result["run_id"], "workflow_commit": workflow_commit,
    "artifact_zip_sha256": sha(zip_raw), "artifact_zip_bytes": len(zip_raw),
    "manifest_entries_verified": len(entries), "artifact_files_preserved": len(names),
    "exact_request_source_guard_audit_assembly_bindings_verified": True,
    "actual_runtime_and_all_nine_package_pins_unchanged": True,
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
