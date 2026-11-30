"""Build and install the current run's freshly checked Green15H1.Common foundation."""
import argparse
from datetime import datetime
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

RUNNER_SHA = "188f01ef6bb19ba659912509235b7eab0a3ccc06b0395a94acc628c520f8b4e4"
FORMAT = "green14-common-foundation-v1"
ORIGIN = {"run_id": "46360528950", "head": "cf6e3f21a82369208117061cfe3a7ad8d17f8131",
          "artifact_id": "15350014270"}
GUARD_NAME = "Green15FoundationGuard.lean"
LOG_DIR = "foundation-logs"


def load_runner(path):
    if path.is_symlink() or not path.is_file() or hashlib.sha256(path.read_bytes()).hexdigest() != RUNNER_SHA:
        raise ValueError("wrong kernel batch runner")
    spec = importlib.util.spec_from_file_location("green14_kernel_batch", path)
    if spec is None or spec.loader is None:
        raise ValueError("cannot import the pinned kernel batch runner")
    runner = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(runner)
    return runner


def guards(r):
    endpoint, sound = r.NS + ".endpointCase", r.NS + ".replayAt_sound"
    checked = (f"\n#check (_root_.{endpoint} : _root_.{r.NS}.Closed _root_.{r.NS}.initial "
               f"→ _root_.{r.TARGET})\n#print axioms _root_.{endpoint}\n"
               f"#print axioms _root_.{sound}\n").encode("utf-8")
    return endpoint, sound, checked, b"import Green15H1.Common\n" + checked


def identity(r, runner_path):
    run_id, head = os.environ.get("GITHUB_RUN_ID", ""), os.environ.get("GITHUB_SHA", "")
    r.insist(re.fullmatch(r"[0-9]+", run_id) and re.fullmatch(r"[0-9a-f]{40}", head),
             "GITHUB_RUN_ID and GITHUB_SHA must identify the active run")
    return {"run_id": run_id, "run_head": head, "pilot_source_origin": ORIGIN,
            "manifest_sha256": r.MANIFEST_SHA, "namespace": r.NS, "target": r.TARGET,
            "runner": r.fingerprint(runner_path), "helper": r.fingerprint(Path(__file__).resolve())}


def atomic_bytes(r, path, data):
    if path.exists() or path.is_symlink():
        r.regular(path)
    with tempfile.NamedTemporaryFile(dir=path.parent, prefix=".green14-tmp-", delete=False) as temp:
        temporary = Path(temp.name)
        try:
            temp.write(data)
            temp.flush()
        except BaseException:
            temporary.unlink(missing_ok=True)
            raise
    try:
        os.replace(temporary, path)
    finally:
        temporary.unlink(missing_ok=True)


def ensure_dirs(r, root, relative):
    current = root
    for component in relative.parts:
        current = current / component
        if not current.exists() and not current.is_symlink():
            current.mkdir()
        r.directory(current)
    return current


def copy_sources(r, source, project, manifest):
    dest = ensure_dirs(r, project, Path("Green15H1"))
    expected = {stem + ".lean" for stem in manifest["files"]}
    existing = {path.name for path in dest.iterdir()}
    r.insist(existing <= expected, "unexpected existing project source files")
    for filename in sorted(expected):
        atomic_bytes(r, dest / filename, r.regular(source / "Green15H1" / filename).read_bytes())
    atomic_bytes(r, project / "manifest.json", r.regular(source / "manifest.json").read_bytes())
    r.validate_sources(project)


def fresh_namespace(r, project):
    parent = ensure_dirs(r, project, r.OBJ_PATH.parent)
    objdir = parent / r.OBJ_PATH.name
    if objdir.exists() or objdir.is_symlink():
        r.directory(objdir)
        shutil.rmtree(objdir)
    objdir.mkdir()
    return objdir


def run_check(r, project, logs, log_name, command, endpoint, sound):
    # Keep the actual process output on failure and replace only our named prior log on retry.
    with tempfile.TemporaryDirectory(dir=logs, prefix="common-run-") as tmp:
        pending = Path(tmp) / log_name
        try:
            record = r.execute(project, pending, command, endpoint, True)
        finally:
            if pending.exists():
                atomic_bytes(r, logs / log_name, r.regular(pending).read_bytes())
    record["audits"] = {endpoint: r.audit_log(logs / log_name, endpoint, True),
                        sound: r.audit_log(logs / log_name, sound, False)}
    return record


def validate_record(r, path, record, command, endpoint, sound):
    keys = {"command", "started_utc", "finished_utc", "elapsed_seconds", "exit_code",
            "timeout_seconds", "axioms", "log", "audits"}
    r.insist(isinstance(record, dict) and set(record) == keys, "invalid compiler record keys")
    elapsed = record["elapsed_seconds"]
    r.insist(type(record["exit_code"]) is int and record["exit_code"] == 0 and
             record["command"] == command and record["timeout_seconds"] == r.TIMEOUT and
             type(elapsed) in (int, float) and 0 <= elapsed < float("inf") and
             datetime.fromisoformat(record["finished_utc"]) >= datetime.fromisoformat(record["started_utc"]),
             "invalid compiler execution record")
    audits = {endpoint: r.audit_log(path, endpoint, True), sound: r.audit_log(path, sound, False)}
    r.insist(record["log"] == r.fingerprint(path) and record["audits"] == audits and
             record["axioms"] == audits[endpoint], "compiler log or axiom audit did not match")


def validate_receipt(r, root, manifest, provenance):
    endpoint, sound, guard, import_guard = guards(r)
    data = r.read_json(root / "foundation.json")
    keys = {"schema", "provenance", "common_source", "guarded_source", "import_guard",
            "build", "fresh_import", "common_objects"}
    r.insist(isinstance(data, dict) and set(data) == keys and data["schema"] == FORMAT and
             data["provenance"] == provenance, "foundation receipt origin or current-run mismatch")
    src = r.regular(root / "Green15H1" / "Common.lean").read_bytes()
    r.insist(data["common_source"] == manifest["files"]["Common"] and
             data["guarded_source"] == r.byte_fingerprint(src + guard) and
             r.regular(root / GUARD_NAME).read_bytes() == import_guard and
             data["import_guard"] == r.byte_fingerprint(import_guard), "foundation source guard mismatch")
    logdir = r.directory(root / LOG_DIR)
    r.strict_names(logdir, ["Common.log", "ImportGuard.log"])
    validate_record(r, logdir / "Common.log", data["build"], r.command_for("Common"), endpoint, sound)
    validate_record(r, logdir / "ImportGuard.log", data["fresh_import"],
                    r.FLAGS + [GUARD_NAME], endpoint, sound)
    objdir = r.directory(root / r.OBJ_PATH)
    r.insist(r.required_objects(objdir, "Common") == data["common_objects"], "Common object fingerprint mismatch")
    r.strict_names(objdir, data["common_objects"])
    return data


def build(r, project, bundle, manifest, provenance):
    endpoint, sound, guard, import_guard = guards(r)
    copy_sources(r, bundle, project, manifest)
    objdir = fresh_namespace(r, project)
    logs = ensure_dirs(r, project, Path(LOG_DIR))
    r.insist({p.name for p in logs.iterdir()} <= {"Common.log", "ImportGuard.log"},
             "unexpected files in the foundation log directory")
    atomic_bytes(r, project / "foundation.json", b'{"status":"building"}\n')
    src = project / "Green15H1" / "Common.lean"
    original = r.regular(src).read_bytes()
    checked = original + guard
    with r.with_guard(src, original, checked):
        built = run_check(r, project, logs, "Common.log", r.command_for("Common"), endpoint, sound)
    r.insist(r.fingerprint(src) == manifest["files"]["Common"], "Common source was not restored")
    compiled = r.required_objects(objdir, "Common")
    r.strict_names(objdir, compiled)
    atomic_bytes(r, project / GUARD_NAME, import_guard)
    imported = run_check(r, project, logs, "ImportGuard.log", r.FLAGS + [GUARD_NAME], endpoint, sound)
    r.insist(r.required_objects(objdir, "Common") == compiled, "fresh import changed the Common object")
    receipt = {"schema": FORMAT, "provenance": provenance, "common_source": manifest["files"]["Common"],
               "guarded_source": r.byte_fingerprint(checked), "import_guard": r.byte_fingerprint(import_guard),
               "build": built, "fresh_import": imported, "common_objects": compiled}
    atomic_bytes(r, project / "foundation.json", (json.dumps(receipt, sort_keys=True, indent=2)+"\n").encode())
    validate_receipt(r, project, manifest, provenance)


def install(r, project, bundle, manifest, provenance):
    receipt = validate_receipt(r, bundle, manifest, provenance)
    copy_sources(r, bundle, project, manifest)
    objdir = fresh_namespace(r, project)
    r.copy_objects(bundle / r.OBJ_PATH, objdir, receipt["common_objects"])
    r.strict_names(objdir, receipt["common_objects"])
    atomic_bytes(r, project / "foundation.json", r.regular(bundle / "foundation.json").read_bytes())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["build", "install"])
    parser.add_argument("--project", required=True, type=Path)
    parser.add_argument("--bundle", required=True, type=Path)
    parser.add_argument("--runner", required=True, type=Path)
    args = parser.parse_args()
    runner = args.runner.absolute()
    r = load_runner(runner)
    project = r.directory(args.project.absolute()).resolve()
    bundle = r.directory(args.bundle.absolute()).resolve()
    r.insist(project != bundle, "source artifact and destination must differ")
    manifest = r.validate_sources(bundle)
    provenance = identity(r, runner)
    if args.action == "build":
        build(r, project, bundle, manifest, provenance)
    else:
        install(r, project, bundle, manifest, provenance)
    print(f"foundation {args.action} complete: {r.fingerprint(project / 'foundation.json')}", flush=True)


if __name__ == "__main__":
    main()
