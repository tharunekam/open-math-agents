"""Measure CaDiCaL's LRAT production for the fixed Green14 H1 CNF."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import time

EXPECTED_CNF_SHA256 = "16453bcd5d4ee6ca779a14ad266e4d8ba183d09a32ec1f3dc4f492a3175338b4"


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--solver", type=Path, required=True)
    parser.add_argument("--cnf", type=Path, required=True)
    parser.add_argument("--proof", type=Path, required=True)
    parser.add_argument("--report", type=Path, required=True)
    parser.add_argument("--timeout-seconds", type=int, default=300)
    options = parser.parse_args()
    if options.timeout_seconds <= 0:
        parser.error("--timeout-seconds must be positive")
    if len({p.resolve() for p in (options.cnf, options.proof, options.report, options.solver)}) != 4:
        parser.error("solver, input, proof and report must be distinct paths")
    if options.proof.exists() or options.report.exists():
        parser.error("use fresh paths for the proof and report")
    cnf_hash = digest(options.cnf)
    if cnf_hash != EXPECTED_CNF_SHA256:
        parser.error(f"input CNF SHA-256 mismatch: {cnf_hash}")

    solver = str(options.solver.resolve())
    version = subprocess.run([solver, "--version"], check=True, capture_output=True, text=True).stdout.strip()
    command = [solver, str(options.cnf), str(options.proof), "--lrat", "--binary=true",
               "--quiet", "--shrink=0", "--unsat"]
    started = time.monotonic()
    try:
        result = subprocess.run(command, capture_output=True, text=True, timeout=options.timeout_seconds)
        code = result.returncode
        output = result.stdout
        errors = result.stderr
        timed_out = False
    except subprocess.TimeoutExpired as exc:
        code = None
        output = (exc.stdout or b"").decode(errors="replace")
        errors = (exc.stderr or b"").decode(errors="replace")
        timed_out = True
    elapsed = round(time.monotonic() - started, 3)
    proof_bytes = options.proof.stat().st_size if options.proof.exists() else 0
    success = code == 20 and "s UNSATISFIABLE" in output.splitlines() and proof_bytes > 0
    report = {
        "purpose": "external solver measurement",
        "cnf_sha256": cnf_hash,
        "solver": solver,
        "solver_version": version,
        "command": command,
        "timeout_seconds": options.timeout_seconds,
        "timed_out": timed_out,
        "elapsed_seconds": elapsed,
        "solver_exit_code": code,
        "solver_stdout": output,
        "solver_stderr": errors,
        "lrat_format": "binary",
        "lrat_bytes": proof_bytes,
        "lrat_sha256": digest(options.proof) if proof_bytes else None,
        "solver_reported_unsat_with_trace": success,
        "lrat_verified": False,
        "lean_kernel_checked": False,
    }
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    options.report.write_text(rendered)
    print(rendered, end="")
    return 0 if success else 1


if __name__ == "__main__":
    raise SystemExit(main())
