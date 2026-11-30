#!/usr/bin/env python3
"""Run the exact baseline/cached Green14 cut-82 pair, without target acceptance."""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import tempfile
import time


FC_PIN = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
LEAN_PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MATHLIB_PIN = "0df444a360eaa60ab8c11dca51a86af692955474"
TARGET = "OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1.H1"
IMPORT = "OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1"
TARGET_SOURCE = "reductions/Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.lean"
TARGET_SHA256 = "78fc66ee67f18397d5fc2660dba274653280d0be12f40754b22521fb2645c97a"
GATES = {
    "tools/check.sh": "566f63c7c34f4541181ffa8a3a7bd2705dd59641b08555f93875abc3300124a6",
    "tools/lint.py": "6dcf3edf50353063d982d6f9b54bdfa86bb8ef4772e8df2d0a86ec09302348ee",
}
SPECS = (
    ("baseline", "Green14CacheBaseline", 396786,
     "ff1796c3c4273fa48230e58eb1d1ba0039312c0cc7c958230279a79e4f107eeb"),
    ("cached", "Green14CacheCandidate", 397037,
     "ae307385b47337acea927f9a03cee9f0576cbc2707ca4940edae6c57ca314fef"),
)
TIMEOUT = 300
GRACE = 10
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PUBLIC_REPORTS = {
    "OMA.green15_diagnostic",
    "OMA.Green14CacheReview.conditionalRegisteredTargetGuard",
    "OMA.W315Gap112.cachedFiniteSubtree82Guard",
}
REPORT = re.compile(r"'([^'\r\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def fingerprint(path):
    require(path.is_file() and not path.is_symlink(), "not a regular file: " + str(path))
    h = hashlib.sha256()
    size = 0
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(chunk)
            size += len(chunk)
    return {"bytes": size, "sha256": h.hexdigest()}


def exact(path, expected, size=None):
    value = fingerprint(path)
    require(value["sha256"] == expected, "source SHA256 mismatch: " + str(path))
    require(size is None or value["bytes"] == size, "source size mismatch: " + str(path))
    return value


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def call(args, cwd):
    return subprocess.check_output(args, cwd=cwd, text=True, timeout=60).strip()


def git(repo, *args):
    return call(["git", *args], repo)


def utc():
    return datetime.now(timezone.utc).isoformat()


def runtime(fc):
    require(git(fc, "rev-parse", "HEAD") == FC_PIN, "formal-conjectures commit mismatch")
    mathlib = fc / ".lake/packages/mathlib"
    require(git(mathlib, "rev-parse", "HEAD") == MATHLIB_PIN, "Mathlib commit mismatch")
    require(not git(mathlib, "diff", "--name-only"), "Mathlib tracked sources changed")
    changed = git(fc, "diff", "--name-only").splitlines()
    require(not any(p.endswith(".lean") or p == "lean-toolchain" for p in changed),
            "formal-conjectures tracked Lean input changed")
    version = call(["lake", "env", "lean", "--version"], fc)
    require("version 4.33.1," in version and LEAN_PIN in version, "Lean runtime mismatch: " + version)
    toolchain = (fc / "lean-toolchain").read_text().strip()
    require(toolchain == "leanprover/lean4:v4.33.1", "Lean toolchain mismatch")
    return {"formal_conjectures_commit": FC_PIN, "mathlib_commit": MATHLIB_PIN,
            "lean_commit": LEAN_PIN, "lean_version": version, "lean_toolchain": toolchain}


def dependency_binding(repo, fc):
    """Bind the canonical source chain and the objects prepared by the workflow."""
    modules = {}
    for folder, namespace, prefix in (("reductions", "OMAReductions", "R_"),
                                      ("statements", "OMAStatements", "S_")):
        for source in (repo / folder).glob("*.lean"):
            name = namespace + "." + prefix + re.sub(r"[^A-Za-z0-9]", "_", source.stem)
            require(name not in modules, "duplicate generated import name")
            modules[name] = source
    pending, checked = [IMPORT], {}
    while pending:
        name = pending.pop()
        if name in checked:
            continue
        require(name in modules, "missing canonical source: " + name)
        original = modules[name]
        rel = str(original.relative_to(repo))
        prepared = fc / (name.replace(".", "/") + ".lean")
        expected = fingerprint(original)
        require(fingerprint(prepared) == expected, "prepared canonical source mismatch: " + name)
        committed = subprocess.check_output(["git", "show", "HEAD:" + rel], cwd=repo, timeout=60)
        require(sha(committed) == expected["sha256"], "uncommitted canonical source: " + rel)
        obj = fc / ".lake/build/lib/lean" / (name.replace(".", "/") + ".olean")
        checked[name] = {"repository_path": rel, "source": expected, "object": fingerprint(obj)}
        for line in original.read_text().splitlines():
            if line.startswith("import "):
                for imported in line.split()[1:]:
                    if imported.startswith(("OMAReductions.", "OMAStatements.")):
                        pending.append(imported)
    require(checked[IMPORT]["source"]["sha256"] == TARGET_SHA256, "registered target changed")
    return checked


def provenance(repo, fc, folder):
    head = git(repo, "rev-parse", "HEAD")
    event_head = os.environ.get("GITHUB_SHA")
    require(event_head is None or head == event_head, "checkout differs from GitHub event head")
    require(not git(repo, "diff", "--name-only"), "repository tracked sources changed")
    require(json.loads((repo / "data/catalog.json").read_text())["meta"]["upstreamCommit"] == FC_PIN,
            "catalog runtime pin changed")
    gates = {name: exact(repo / name, expected) for name, expected in GATES.items()}
    exact(repo / TARGET_SOURCE, TARGET_SHA256)
    sources = {}
    for label, module, size, expected in SPECS:
        path = folder / (module + ".lean")
        rel = str(path.relative_to(repo))
        value = exact(path, expected, size)
        committed = subprocess.check_output(["git", "show", "HEAD:" + rel], cwd=repo, timeout=60)
        require(sha(committed) == expected, "source differs from committed diagnostic: " + rel)
        sources[label] = {"module": module, "repository_path": rel, **value}
    return {"head_commit": head, "head_tree": git(repo, "rev-parse", "HEAD^{tree}"),
            "event_ref": os.environ.get("GITHUB_REF"), "run_id": os.environ.get("GITHUB_RUN_ID"),
            "runner": fingerprint(Path(__file__)), "sources": sources, "unchanged_gates": gates,
            "runtime": runtime(fc), "canonical_imports": dependency_binding(repo, fc),
            "target": TARGET, "full_target_proved": False, "official_acceptance": False}


def audit(log, code, module, timed_out=False):
    errors = []
    if code != 0:
        errors.append("compiler process exit was " + str(code))
    if timed_out:
        errors.append("300-second process timeout")
    if "sorryAx" in log or re.search(r"(^|\n).*\berror:", log):
        errors.append("compiler error or sorryAx present")
    matches = list(REPORT.finditer(log))
    starts = re.findall(r"'[^'\r\n]+' (?:depends on axioms:|does not depend on any axioms)", log)
    if len(matches) != 4 or len(starts) != 4:
        errors.append("expected exactly four complete axiom reports")
    reports = {}
    for match in matches:
        name, body = match.groups()
        axioms = [] if body is None else [a.strip() for a in body.split(",") if a.strip()]
        if name in reports:
            errors.append("duplicate axiom report: " + name)
        reports[name] = axioms
        if not set(axioms) <= ALLOWED_AXIOMS:
            errors.append("unapproved axioms: " + name)
    private = [name for name in reports if re.fullmatch(
        r"_private\." + re.escape(module) + r"\.\d+\.OMA\.W315Gap112\.timedSubtree82", name)]
    if len(private) != 1 or set(reports) != PUBLIC_REPORTS | set(private):
        errors.append("report names do not match both exact proofs and both guards")
    return {"passed": not errors, "errors": errors, "axiom_reports": reports,
            "compiler_returncode": code, "timed_out": timed_out}


def terminate_group(process):
    for sig, grace in ((signal.SIGTERM, GRACE), (signal.SIGKILL, GRACE)):
        try:
            os.killpg(process.pid, sig)
        except ProcessLookupError:
            pass
        try:
            process.wait(timeout=grace)
            # The parent may exit before a child; SIGKILL any remaining group.
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            return
        except subprocess.TimeoutExpired:
            continue
    raise RuntimeError("process group did not terminate after SIGKILL")


def run_one(label, module, size, expected, folder, fc, out, object_dir):
    source = folder / (module + ".lean")
    source_info = exact(source, expected, size)
    compiled = fc / source.name
    require(not compiled.exists() and not compiled.is_symlink(), "diagnostic source destination exists")
    output_source = out / source.name
    require(not output_source.exists(), "diagnostic output source exists")
    source_bytes = source.read_bytes()
    compiled.write_bytes(source_bytes)
    output_source.write_bytes(source_bytes)
    obj = object_dir / (module + ".olean")
    log_path, resource_path = out / (label + ".log"), out / (label + "-resources.log")
    command = ["/usr/bin/time", "-v", "-o", str(resource_path), "lake", "env", "lean", "-j1",
               "-DElab.async=false", "-M10000", "-o", str(obj), compiled.name]
    started_utc, start = utc(), time.monotonic()
    timed_out = False
    try:
        with log_path.open("wb") as stream:
            process = subprocess.Popen(command, cwd=fc, stdout=stream, stderr=subprocess.STDOUT,
                                       start_new_session=True)
            try:
                code = process.wait(timeout=TIMEOUT)
            except subprocess.TimeoutExpired:
                timed_out = True
                terminate_group(process)
                code = process.returncode
        elapsed = round(time.monotonic() - start, 3)
        log = log_path.read_bytes()
        result = audit(log.decode(errors="replace"), code, module, timed_out)
        object_info = fingerprint(obj) if obj.is_file() else None
        if result["passed"] and object_info is None:
            result["passed"] = False
            result["errors"].append("successful compile did not emit the requested object")
        resources = resource_path.read_text(errors="replace") if resource_path.is_file() else ""
        peak = re.search(r"Maximum resident set size \(kbytes\):\s*(\d+)", resources)
        result.update({"variant": label, "module": module, "source": source_info,
                       "log": fingerprint(log_path),
                       "resources": fingerprint(resource_path) if resource_path.is_file() else None,
                       "object": object_info, "object_retained": False,
                       "started_utc": started_utc, "finished_utc": utc(),
                       "elapsed_seconds": elapsed, "maximum_rss_kib": int(peak[1]) if peak else None,
                       "command": command,
                       "limits": {"timeout_seconds": TIMEOUT, "termination_grace_seconds": GRACE,
                                  "lean_memory_option_mb": 10000, "address_space_cap": None},
                       "full_target_proved": False, "official_acceptance": False})
        require(fingerprint(compiled) == source_info, "compiler input changed during execution")
        write_json(out / (label + "-result.json"), result)
        return result
    finally:
        compiled.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--fc", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    repo, fc, out = args.repo.resolve(), args.fc.resolve(), args.out.resolve()
    folder = Path(__file__).resolve().parent
    require(folder.is_relative_to(repo), "runner is outside the reviewed repository")
    require(out != repo and out != fc and out != folder, "invalid result directory")
    out.mkdir(parents=True, exist_ok=True)
    require(not any(out.iterdir()), "result directory must be empty")
    data = provenance(repo, fc, folder)
    write_json(out / "provenance.json", data)
    outcomes = {}
    with tempfile.TemporaryDirectory(prefix="green14-cache-objects-", dir=fc) as temporary:
        for spec in SPECS:
            result = run_one(*spec, folder, fc, out, Path(temporary))
            outcomes[spec[0]] = result
            print(json.dumps({"variant": spec[0], "passed": result["passed"],
                              "elapsed_seconds": result["elapsed_seconds"],
                              "maximum_rss_kib": result["maximum_rss_kib"],
                              "errors": result["errors"]}), flush=True)
    passed = all(r["passed"] for r in outcomes.values())
    comparison = None
    if passed:
        a, b = outcomes["baseline"], outcomes["cached"]
        comparison = {"cached_minus_baseline_seconds": round(b["elapsed_seconds"] - a["elapsed_seconds"], 3),
                      "cached_minus_baseline_rss_kib": b["maximum_rss_kib"] - a["maximum_rss_kib"]
                      if a["maximum_rss_kib"] is not None and b["maximum_rss_kib"] is not None else None,
                      "caveat": "One sequential pair on one runner; not a generalized performance result."}
    write_json(out / "summary.json", {"schema": "green14-cache-paired-probe-v1",
               "passed": passed, "variants": outcomes, "comparison": comparison,
               "provenance_sha256": fingerprint(out / "provenance.json")["sha256"],
               "scope": "Unconditional cut 82 plus explicit conditional endpoint, out of 215 cuts",
               "full_target_proved": False, "official_acceptance": False})
    return 0 if passed else 1


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as error:
        print("cache probe runner failed: " + str(error), file=sys.stderr, flush=True)
        sys.exit(2)
