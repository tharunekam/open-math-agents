"""Compile the frozen squarefree theorem and an independent imported type guard."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

SOURCE_SHA = "acadb03dbd7da7e7e2f93dc7997837559b7329001603c27a7d0d3fcc70feb32c"
AUDITOR_SHA = "188f01ef6bb19ba659912509235b7eab0a3ccc06b0395a94acc628c520f8b4e4"
DECL = "A235334Review.squarefree"
GUARD = """import A235334Squarefree

#check (_root_.A235334Review.squarefree :
  ∀ n : ℕ, 0 < n →
    (∀ a b : ℕ, 0 < a → 0 < b → a * b = n → IsSquare (a + b)) → Squarefree n)
#print axioms _root_.A235334Review.squarefree
"""


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    source, auditor_path, project, output = map(Path, sys.argv[1:])
    if digest(source) != SOURCE_SHA or digest(auditor_path) != AUDITOR_SHA:
        raise ValueError("source or axiom-auditor hash mismatch")
    output.mkdir(parents=True, exist_ok=False)
    spec = importlib.util.spec_from_file_location("verified_axiom_auditor", auditor_path)
    auditor = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(auditor)
    target = project / "A235334Squarefree.lean"
    guard = project / "A235334SquarefreeGuard.lean"
    shutil.copyfile(source, target)
    guard.write_text(GUARD, encoding="utf-8")
    obj = project / ".lake/build/lib/lean/A235334Squarefree.olean"
    obj.parent.mkdir(parents=True, exist_ok=True)
    flags = ["lake", "env", "lean", "-j1", "-DElab.async=false", "-M10000"]
    stages = []
    for name, args in [
        ("source", ["-o", str(obj), target.name]),
        ("import-guard", [guard.name]),
    ]:
        logfile = output / (name + ".log")
        start = time.monotonic()
        with logfile.open("wb") as stream:
            result = subprocess.run(flags + args, cwd=project, stdout=stream,
                                    stderr=subprocess.STDOUT, timeout=300)
        body = logfile.read_text(encoding="utf-8")
        print(body, flush=True)
        if result.returncode != 0:
            raise RuntimeError(f"{name} compiler exit {result.returncode}")
        axioms = auditor.audit_log(logfile, DECL, True)
        stages.append({"stage": name, "exit_code": result.returncode,
                       "elapsed_seconds": round(time.monotonic() - start, 3),
                       "log_sha256": digest(logfile), "axioms": axioms})
    for p in [target, guard]:
        shutil.copyfile(p, output / p.name)
    objects = []
    for p in sorted(obj.parent.glob("A235334Squarefree.olean*")):
        objects.append({"name": p.name, "sha256": digest(p), "bytes": p.stat().st_size})
        shutil.copyfile(p, output / p.name)
    if not objects:
        raise RuntimeError("compiled module object missing")
    receipt = {
        "format": "a235334-squarefree-kernel-v1",
        "kernel_verified_squarefree": True,
        "parent_conjecture_solved": False,
        "official_acceptance": False,
        "run_id": os.environ["GITHUB_RUN_ID"],
        "run_head": os.environ["GITHUB_SHA"],
        "source_sha256": SOURCE_SHA,
        "guard_sha256": digest(guard),
        "axiom_auditor_sha256": AUDITOR_SHA,
        "runner_sha256": digest(Path(__file__)),
        "declaration": DECL,
        "statement": "For every positive natural n, if every positive factor pair has square sum, then n is squarefree.",
        "imported_statement_blob": "32d17c25249dd937b0095d3c7b3f06daf1cb765d",
        "formal_conjectures_commit": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
        "mathlib_commit": "0df444a360eaa60ab8c11dca51a86af692955474",
        "stages": stages,
        "objects": objects,
    }
    text = json.dumps(receipt, indent=2, sort_keys=True) + "\n"
    (output / "result.json").write_text(text, encoding="utf-8")
    print(text, flush=True)


if __name__ == "__main__":
    main()
