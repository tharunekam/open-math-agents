"""Bind one proof to a pinned, unchanged upstream checker; retain actual evidence."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(os.environ.get("GITHUB_WORKSPACE", Path.cwd())).resolve()
SOURCE = ROOT / "control/research/controller-checks/erdos945-roth"
EVIDENCE = ROOT / "erdos945-evidence"
CHECKER = ROOT / "checker"
FC = ROOT / "fc"
ID = "Erdos945.erdos_945.variants.constant.R2.H2.R1.H2"
PROOF = f"proofs/{ID}.lean"
TARGET = "OMA.R_Erdos945_erdos_945_variants_constant_R2_H2_R1.H2"
MODULE = "OMAReductions.R_Erdos945_erdos_945_variants_constant_R2_H2_R1"
CHECKER_COMMIT = "2b7411538c6a3dbd67f8188530ad4a2ac153c0f5"
FC_COMMIT = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB_COMMIT = "0df444a360eaa60ab8c11dca51a86af692955474"
REDUCTION = "reductions/Erdos945.erdos_945.variants.constant.R2.H2.R1.lean"
REDUCTION_BLOB = "f303884eae86ca468af453fc29e0be78d931b647"


def command(args, cwd):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write_json(name, value):
    EVIDENCE.mkdir(exist_ok=True)
    (EVIDENCE / name).write_text(json.dumps(value, indent=2) + "\n")


def checked(condition, message):
    if not condition:
        raise RuntimeError(message)


def prepare():
    EVIDENCE.mkdir(exist_ok=True)
    manifest = json.loads((SOURCE / "manifest.json").read_text())
    proof_source = SOURCE / f"{ID}.lean"
    checked(manifest["problem"] == ID, "Wrong manifest problem")
    checked(manifest["proof_sha256"] == sha256(proof_source), "Proof bytes differ from manifest")
    checked(command(["git", "rev-parse", "HEAD"], CHECKER) == CHECKER_COMMIT,
            "Wrong upstream checker revision")
    checked(command(["git", "status", "--porcelain", "--", "tools", "data", "reductions", "statements"], CHECKER) == "",
            "Upstream checker inputs were changed")
    checked(command(["git", "hash-object", REDUCTION], CHECKER) == REDUCTION_BLOB,
            "Wrong immediate reduction bytes")
    checked(command(["git", "rev-parse", "HEAD"], FC) == FC_COMMIT,
            "Wrong formal-conjectures revision")
    catalogue = json.loads((CHECKER / "data/catalog.json").read_text())
    checked(catalogue["meta"]["upstreamCommit"] == FC_COMMIT, "Catalogue dependency mismatch")
    checked((FC / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1",
            "Wrong pinned compiler")
    (CHECKER / "proofs").mkdir(exist_ok=True)
    checked(not (CHECKER / PROOF).exists(), "The proof path already exists")
    checked(command(["git", "ls-tree", "HEAD", "--", PROOF], CHECKER) == "",
            "The proof is already present in the pinned upstream tree")
    shutil.copyfile(proof_source, CHECKER / PROOF)
    shutil.copyfile(proof_source, EVIDENCE / f"{ID}.lean")
    shutil.copyfile(SOURCE / "manifest.json", EVIDENCE / "manifest.json")
    write_json("binding.json", {
        "problem": ID, "proof_path": PROOF, "proof_sha256": sha256(proof_source),
        "target": TARGET, "module": MODULE, "checker_commit": CHECKER_COMMIT,
        "formal_conjectures_commit": FC_COMMIT, "mathlib_commit": MATHLIB_COMMIT,
        "reduction_blob": REDUCTION_BLOB,
        "checker_sha256": {p: sha256(CHECKER / p) for p in
                           ("tools/check.sh", "tools/lint.py", "tools/oma_audit.lean")},
        "source_commit": os.environ.get("GITHUB_SHA"),
    })
    completed = subprocess.run(["python3", "-I", "tools/lint.py", PROOF, "data/catalog.json"],
                               cwd=CHECKER, capture_output=True, text=True)
    (EVIDENCE / "lint.json").write_text(completed.stdout)
    (EVIDENCE / "lint_stderr.txt").write_text(completed.stderr)
    checked(completed.returncode == 0, "The unchanged upstream linter rejected the proof")
    print(completed.stdout)


def environment():
    compiler = command([str(ROOT / ".elan/bin/lake"), "env", "lean", "--version"], FC)
    checked("version 4.33.1" in compiler, "Unexpected Lean executable")
    mathlib = command(["git", "rev-parse", "HEAD"], FC / ".lake/packages/mathlib")
    checked(mathlib == MATHLIB_COMMIT, "Unexpected Mathlib revision")
    checked(command(["git", "status", "--porcelain", "--untracked-files=no"],
                    FC / ".lake/packages/mathlib") == "", "Modified Mathlib source")
    write_json("environment.json", {"compiler": compiler, "mathlib_commit": mathlib})
    print(compiler)


def finalize():
    verdict_path = EVIDENCE / "verdict.json"
    verdict = json.loads(verdict_path.read_text()) if verdict_path.exists() else {
        "verdict": "fault", "reason": "No official checker verdict was produced"}
    exit_path = EVIDENCE / "check_exit_code.txt"
    exit_code = int(exit_path.read_text().strip()) if exit_path.exists() else None
    bound_path = EVIDENCE / "binding.json"
    bound = json.loads(bound_path.read_text()) if bound_path.exists() else {}
    actual_hash = sha256(CHECKER / PROOF) if (CHECKER / PROOF).exists() else None
    checks_unchanged = all((CHECKER / p).exists() and sha256(CHECKER / p) == digest
                           for p, digest in bound.get("checker_sha256", {}).items())
    passed = (verdict.get("verdict") == "accepted" and exit_code == 0
              and verdict.get("problem") == ID and verdict.get("theorem") == "OMA.solution"
              and verdict.get("target") == TARGET and verdict.get("imports") == MODULE
              and actual_hash is not None and actual_hash == bound.get("proof_sha256")
              and bool(bound.get("checker_sha256")) and checks_unchanged
              and (EVIDENCE / "environment.json").exists())
    result = {"status": "official_checked" if passed else "not_verified", "problem": ID,
              "proof_sha256": actual_hash, "check_exit_code": exit_code,
              "checker_unchanged": checks_unchanged, "verdict": verdict,
              "source_commit": os.environ.get("GITHUB_SHA"),
              "run_id": os.environ.get("GITHUB_RUN_ID"),
              "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
              "upstream_acceptance": False}
    write_json("result.json", result)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    {"prepare": prepare, "environment": environment, "finalize": finalize}[sys.argv[1]]()
