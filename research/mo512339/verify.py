"""Run the MO512339 standalone theorem and independent mathematical guard in pinned Lean."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


FC_REV = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB_REV = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN_REV = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
FILES = {
    "PrimeCyclic.lean": "acb05b20319ad0c1fb6e79613a6e0e9b9784674ab2f9e47246a50f00e7f8eca3",
    "Guard.lean": "f7457fda1fa09d3885530c801e67c3c8c456c62576786a7c2b39fcfc1521b52b",
}
THEOREMS = ("PrimeCyclic.prime_cyclic_counterexample", "MO512339Audit.prime_cyclic_target")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def check(condition, message):
    if not condition:
        raise ValueError(message)


def output(command, cwd):
    return subprocess.check_output(command, cwd=cwd, text=True).strip()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def write_json(path, data):
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")


def parse_axioms(log):
    reports = {}
    for name in THEOREMS:
        expression = (r"^'" + re.escape(name) + r"' (?:does not depend on any axioms"
                      r"|depends on axioms: \[([^\]]*)\])[ \t]*\r?$")
        matches = list(re.finditer(expression, log, re.MULTILINE))
        check(len(matches) == 1, f"expected exactly one axiom report for {name}")
        names = sorted({x.strip() for x in (matches[0][1] or "").split(",") if x.strip()})
        check(set(names) <= AXIOMS, f"additional axiom for {name}: {names}")
        reports[name] = names
    return reports


def verify(checkout, fc, evidence):
    env = os.environ
    head = output(["git", "rev-parse", "HEAD"], checkout)
    check(head == env["GITHUB_SHA"], "input checkout differs from the triggering commit")
    check(output(["git", "rev-parse", "HEAD"], fc) == FC_REV, "FormalConjectures revision differs")
    check((fc / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1", "unexpected toolchain")
    manifest = json.loads((fc / "lake-manifest.json").read_text())
    packages = {}
    for item in manifest["packages"]:
        name = item["name"]
        revision = output(["git", "rev-parse", "HEAD"], fc / ".lake/packages" / name)
        check(revision == item["rev"], f"dependency revision differs: {name}")
        packages[name] = revision
    check(packages["mathlib"] == MATHLIB_REV, "unexpected Mathlib pin")
    lake = str(Path(env["ELAN_HOME"]) / "bin/lake")
    version = output([lake, "env", "lean", "--version"], fc)
    check("version 4.33.1," in version and LEAN_REV in version, f"unexpected Lean: {version}")
    metadata = {"commit": head, "run_id": env["GITHUB_RUN_ID"], "run_attempt": env["GITHUB_RUN_ATTEMPT"],
                "formal_conjectures": FC_REV, "packages": packages, "lean_version": version,
                "lake_version": output([lake, "--version"], fc), "source_files": {}}
    for name, expected in FILES.items():
        path = "research/mo512339/" + name
        data = (checkout / path).read_bytes()
        identity = output(["git", "ls-tree", "HEAD", "--", path], checkout).split(None, 3)
        check(len(identity) == 4 and identity[:2] == ["100644", "blob"], f"expected regular Git blob: {path}")
        check(digest(data) == expected, f"expected source hash differs: {path}")
        check(data == subprocess.check_output(["git", "show", "HEAD:" + path], cwd=checkout), f"changed input: {path}")
        check(not re.search(rb"\b(?:sorry|sorryAx|admit|native_decide|axiom)\b", data), f"proof shortcut in {name}")
        metadata["source_files"][path] = {"sha256": expected, "git_blob": identity[2], "bytes": len(data)}
        (evidence / name).write_bytes(data)
    runner = checkout / "research/mo512339/verify.py"
    workflow = checkout / ".github/workflows/research-mo512339-prime-cyclic.yml"
    metadata["verifier_sha256"] = {str(p.relative_to(checkout)): digest(p.read_bytes()) for p in (runner, workflow)}
    write_json(evidence / "inputs.json", metadata)

    # The Lake environment already searches this library directory. Use an unused
    # module name and import the resulting olean in a fresh Lean process.
    module = "MO512339PrimeCyclicProof"
    library = fc / ".lake/build/lib/lean"
    library.mkdir(parents=True, exist_ok=True)
    olean = library / (module + ".olean")
    check(not olean.exists(), "unexpected pre-existing proof module")
    for phase, source, filename, options in (
        ("proof", "PrimeCyclic.lean", module + ".lean", ["-o", str(olean)]),
        ("audit", "Guard.lean", "MO512339PrimeCyclicAudit.lean", []),
    ):
        destination = fc / filename
        check(not destination.exists(), f"unexpected pre-existing source: {filename}")
        shutil.copyfile(evidence / source, destination)
        argv = ["timeout", "--kill-after=30s", "1800", lake, "env", "lean", *options, filename]
        with (evidence / (phase + ".log")).open("wb") as log:
            proc = subprocess.run(argv, cwd=fc, stdout=log, stderr=subprocess.STDOUT)
        logs = (evidence / (phase + ".log")).read_text(errors="replace")
        print(logs, flush=True)
        write_json(evidence / (phase + "-exit.json"), {"argv": argv, "exit_code": proc.returncode})
        check(proc.returncode == 0 and not re.search(r":\d+:\d+: error:", logs), f"Lean {phase} failed")
    return {"status": "standalone_kernel_checked", "theorems": parse_axioms(logs),
            "proof_olean_sha256": digest(olean.read_bytes()), "source_sha256": FILES["PrimeCyclic.lean"],
            "guard_sha256": FILES["Guard.lean"], "commit": head, "canonical_acceptance": False}


def main():
    root = Path(os.environ["GITHUB_WORKSPACE"])
    evidence = root / "evidence"
    evidence.mkdir(exist_ok=True)
    try:
        result = verify(root / "inputs", Path(os.environ["OMA_FC"]), evidence)
    except Exception as error:
        write_json(evidence / "result.json", {"status": "failed", "error": str(error), "canonical_acceptance": False})
        raise
    write_json(evidence / "result.json", result)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
