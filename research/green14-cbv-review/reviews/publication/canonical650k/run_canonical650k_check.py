"""Check the 19 unregistered conditional Green14 reductions and their imported types."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

MANIFEST = "5700f7ddafba74a0895f471af995737e117394046964de5cf41eae1591421ea0"
AUDITOR = "188f01ef6bb19ba659912509235b7eab0a3ccc06b0395a94acc628c520f8b4e4"
PARENT = "Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1"
BASE_MODULE = "OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1"
DECL_ROOT = "OMA."
FLAGS = ["lake", "env", "lean", "-j1", "-DElab.async=false", "-M10000"]
OBJECT_BASE = Path(".lake/build/lib/lean/OMAReductions")


def load_auditor(path):
    if path.is_symlink() or hashlib.sha256(path.read_bytes()).hexdigest() != AUDITOR:
        raise ValueError("incorrect kernel auditor")
    spec = importlib.util.spec_from_file_location("kernel_auditor", path)
    auditor = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(auditor)
    auditor.TIMEOUT = 300
    auditor.insist(auditor.FLAGS == FLAGS, "unexpected compiler flags")
    return auditor


def commands(stem, probe):
    return [FLAGS + ["-o", str(OBJECT_BASE / (stem + ".olean")), f"OMAReductions/{stem}.lean"],
            FLAGS + [probe]]


def compile_one(stem, probe):
    # Called inside the audited process group. A failure in either Lean invocation propagates.
    if not re.fullmatch(r"R_Green14_[A-Za-z0-9_]+", stem) or not re.fullmatch(r"Canonical650kProbe\d{2}\.lean", probe):
        raise ValueError("unexpected module or probe name")
    for cmd in commands(stem, probe):
        print("+", " ".join(cmd), flush=True)
        result = subprocess.run(cmd)
        print(f"Lean process exit={result.returncode}", flush=True)
        if result.returncode:
            return result.returncode if result.returncode > 0 else 128 - result.returncode
    return 0


def inventory(r, src):
    path = src / "manifest.json"
    r.insist(r.fingerprint(path)["sha256"] == MANIFEST, "wrong candidate manifest")
    manifest = r.read_json(path)
    rows = manifest["reductions"]
    r.insist(manifest["registered_parent"] == PARENT and len(rows) == 19
             and len(manifest["terminals"]) == 56, "wrong candidate frontier")
    available = {BASE_MODULE}
    names = []
    for row in rows:
        ident = row["reduction"]
        r.insist(re.fullmatch(r"Green14\.W_3_15(?:\.(?:R|H)\d+)+", ident), "invalid reduction identifier")
        module = "OMAReductions.R_" + ident.replace(".", "_")
        r.insist(row["result_module"] == module and module not in available
                 and row["import_module"] in available, "incorrect module or dependency order")
        available.add(module)
        name = ident + ".lean"
        names.append(name)
        source, guard = src / "reductions" / name, src / "guards" / (name + ".txt")
        r.insist(r.fingerprint(source) == {"sha256": row["source_sha256"], "bytes": row["source_bytes"]}
                 and r.fingerprint(guard)["sha256"] == row["guard_sha256"], "source or guard mismatch")
        r.insist(source.read_text().splitlines()[:2] == ["import " + row["import_module"], "import Mathlib"],
                 "unexpected imports")
    r.strict_names(src / "reductions", names)
    r.strict_names(src / "guards", [name + ".txt" for name in names])
    return rows


def run_checked(r, project, log, command, decl, record):
    start = time.monotonic()
    record["command"] = command
    try:
        record.update(r.execute(project, log, command, decl, True))
    except Exception as exc:
        record["error"] = str(exc)
        if isinstance(exc, subprocess.TimeoutExpired):
            record["timed_out"] = True
        raise
    finally:
        record.setdefault("elapsed_seconds", round(time.monotonic() - start, 3))
        if log.exists():
            record["log"] = r.fingerprint(log)
            print(log.read_text(encoding="utf-8", errors="replace"), flush=True)


def verify(src, audit_path, project, out):
    r = load_auditor(audit_path)
    rows = inventory(r, src)
    out.mkdir(parents=True, exist_ok=False)
    logs = out / "logs"
    logs.mkdir()
    shutil.copyfile(src / "manifest.json", out / "manifest.json")
    receipt = {
        "schema": "green14-canonical650k-reduction-audit-v1",
        "scope": "Conditional implications from proposed child propositions to their parent.",
        "kernel_verified_reductions": False, "official_acceptance": False,
        "registered_new_reductions": 0, "terminal_proofs_checked": 0, "candidate_terminal_count": 56,
        "run_id": os.environ["GITHUB_RUN_ID"], "run_head": os.environ["GITHUB_SHA"],
        "manifest_sha256": MANIFEST, "auditor_sha256": AUDITOR, "runner": r.fingerprint(Path(__file__)),
        "original_reduction_blob": "3c13ae02855a990d0a05c3d0dac4b8d1aaae58c6",
        "formal_conjectures_commit": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
        "mathlib_commit": "0df444a360eaa60ab8c11dca51a86af692955474", "reductions": [],
    }
    sources = []
    object_dir = project / OBJECT_BASE
    stems = [row["result_module"].split(".")[1] for row in rows]
    try:
        combined = b"".join(("import " + row["result_module"] + "\n").encode() for row in rows) + b"\n"
        decls = []
        with r.isolate_objects(r.directory(object_dir), stems):
            for i, (row, stem) in enumerate(zip(rows, stems, strict=True)):
                name = row["reduction"] + ".lean"
                guard = (src / "guards" / (name + ".txt")).read_bytes()
                decl = DECL_ROOT + stem + ".main"
                decls.append(decl)
                combined += guard + b"\n"
                target = project / "OMAReductions" / (stem + ".lean")
                probe = project / f"Canonical650kProbe{i:02d}.lean"
                for dest, body in [(target, (src / "reductions" / name).read_bytes()),
                                   (probe, ("import " + row["result_module"] + "\n\n").encode() + guard)]:
                    with dest.open("xb") as f:
                        sources.append(dest)
                        f.write(body)
                r.insist(r.fingerprint(target)["sha256"] == row["source_sha256"], "staged source differs")
                record = {"module": row["result_module"], "declaration": decl, "heap": row["heap"],
                          "source": r.fingerprint(target), "guard_sha256": row["guard_sha256"],
                          "import_probe": r.fingerprint(probe), "lean_commands": commands(stem, probe.name)}
                receipt["reductions"].append(record)
                run_checked(r, project, logs / f"reduction-{i:02d}.log",
                            [sys.executable, "-I", str(Path(__file__).resolve()), "--compile-one", stem, probe.name],
                            decl, record)
                record["objects"] = r.required_objects(object_dir, stem)
                r.write_json(out / "result.json", receipt)
            guard_file = "Canonical650kCombinedGuard.lean"
            (out / guard_file).write_bytes(combined)
            with (project / guard_file).open("xb") as f:
                sources.append(project / guard_file)
                f.write(combined)
            log = logs / "combined-import.log"
            final = {"guard": r.fingerprint(out / guard_file)}
            receipt["combined_import"] = final
            run_checked(r, project, log, FLAGS + [guard_file], decls[0], final)
            final["declaration_axioms"] = {decl: r.audit_log(log, decl, True) for decl in decls}
            for row in receipt["reductions"]:
                r.insist(row["axioms"] == final["declaration_axioms"][row["declaration"]],
                         "imported axiom report changed")
            receipt["kernel_verified_reductions"] = True
    except Exception as exc:
        receipt["error"] = str(exc)
        raise
    finally:
        for path in sources:
            path.unlink(missing_ok=True)
        r.write_json(out / "result.json", receipt)
        print(json.dumps(receipt, indent=2, sort_keys=True), flush=True)


if __name__ == "__main__":
    if len(sys.argv) == 4 and sys.argv[1] == "--compile-one":
        sys.exit(compile_one(sys.argv[2], sys.argv[3]))
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("inputs", "auditor", "project", "output"):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    verify(*(getattr(args, key).resolve() for key in ("inputs", "auditor", "project", "output")))
