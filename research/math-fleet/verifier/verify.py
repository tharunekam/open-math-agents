#!/usr/bin/env python3
"""Constrained request/staging/evidence adapter; the pinned official checker decides."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from datetime import datetime, timezone

PINS = {
    "checker_repository": "lefttosolve2/open-math-agents",
    "checker_commit": "e191f84ed55c2358d609a1160837cbc1397e06bd",
    "formal_conjectures_repository": "google-deepmind/formal-conjectures",
    "formal_conjectures_commit": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
    "mathlib_commit": "0df444a360eaa60ab8c11dca51a86af692955474",
    "lean_toolchain": "leanprover/lean4:v4.33.1",
}
CHECKER_HASHES = {
    "tools/check.sh": "566f63c7c34f4541181ffa8a3a7bd2705dd59641b08555f93875abc3300124a6",
    "tools/lint.py": "6dcf3edf50353063d982d6f9b54bdfa86bb8ef4772e8df2d0a86ec09302348ee",
    "tools/oma_audit.lean": "a02f308e18dd140361e4a3f32d2f115dea2b9bcc8d699811cf9dcb8da32b506c",
}
REQUEST_PATH = "research/math-fleet/verifier/request.json"
EXECUTABLE_PATHS = {".github/workflows/math-fleet-verify.yml", "research/math-fleet/verifier/verify.py",
                    "research/math-fleet/verifier/lake-log.py"}
ROOT = Path(os.environ.get("GITHUB_WORKSPACE", ".")).absolute()
CONTROL, CHECKER, SOURCE, FC = (ROOT / p for p in ("control", "checker", "source", "fc"))
OUT = ROOT / "evidence"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def blob_id(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def no_duplicates(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "duplicate JSON key: " + key)
        result[key] = value
    return result


def validate_request(raw):
    require(len(raw) <= 8192, "request exceeds 8192 bytes")
    d = json.loads(raw, object_pairs_hook=no_duplicates)
    keys = set(PINS) | {"schema_version", "request_id", "purpose", "target_id", "source_repository",
                        "source_commit", "proof_path", "proof_sha256", "proof_git_blob"}
    require(isinstance(d, dict) and set(d) == keys, "unexpected or missing manifest fields")
    require(type(d["schema_version"]) is int and d["schema_version"] == 1, "unsupported schema")
    require(all(type(v) is str for k, v in d.items() if k != "schema_version"), "fields must be strings")
    require(re.fullmatch(r"[a-z0-9][a-z0-9-]{0,79}", d["request_id"]), "invalid request_id")
    require(d["purpose"] in {"ci_deployment_validation", "proof_verification"}, "invalid purpose")
    require(d["source_repository"] in {"tharunekam/open-math-agents", PINS["checker_repository"]},
            "source repository is not approved")
    require(re.fullmatch(r"[A-Za-z0-9_][A-Za-z0-9_.'-]{0,199}", d["target_id"]), "invalid target_id")
    require(d["proof_path"] == "proofs/" + d["target_id"] + ".lean", "noncanonical proof path")
    for key, size in (("source_commit", 40), ("proof_git_blob", 40), ("proof_sha256", 64)):
        require(re.fullmatch(r"[0-9a-f]{%d}" % size, d[key]), "invalid " + key)
    for key, value in PINS.items():
        require(d[key] == value, "pin mismatch: " + key)
    return d


def verification_key(d):
    # A different request label or source commit with unchanged proof bytes is not new work.
    fields = {k: d[k] for k in (*PINS, "proof_path", "proof_sha256")}
    return digest(json.dumps(fields, sort_keys=True, separators=(",", ":")).encode())


def write_json(name, value):
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / name).write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def read_json(path):
    return json.loads(Path(path).read_text(), object_pairs_hook=no_duplicates)


def git(repo, *args, check=True):
    return subprocess.run(["git", "-C", str(repo), *args], check=check, capture_output=True)


def head(repo, want):
    actual = git(repo, "rev-parse", "HEAD").stdout.decode().strip()
    require(actual == want, "checkout mismatch: " + str(repo))
    return actual


def request():
    return validate_request((OUT / "request.json").read_bytes())


def outputs(values):
    if os.environ.get("GITHUB_OUTPUT"):
        with open(os.environ["GITHUB_OUTPUT"], "a") as f:
            for k, v in values.items():
                f.write(f"{k}={v}\n")


def validate():
    raw = (CONTROL / REQUEST_PATH).read_bytes()
    d = validate_request(raw)
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "request.json").write_bytes(raw)
    require(os.environ.get("GITHUB_REF") == "refs/heads/research/math-fleet/w10", "wrong verifier branch")
    head(CONTROL, os.environ["GITHUB_SHA"])
    # Exactly one commit per push: otherwise intermediate request commits would never run.
    parent = git(CONTROL, "rev-parse", "HEAD^1").stdout.decode().strip()
    event = read_json(os.environ["GITHUB_EVENT_PATH"])
    require(not event.get("forced") and not event.get("deleted"), "forced/deleted pushes are not verification requests")
    require(event.get("before") == parent and event.get("after") == os.environ["GITHUB_SHA"],
            "push must contain exactly one new commit")
    changed = set(git(CONTROL, "diff", "--name-only", "HEAD^1", "HEAD").stdout.decode().splitlines())
    run = bool(changed & (EXECUTABLE_PATHS | {REQUEST_PATH}))
    # No semantic-hash skipping: it could hide a failed run after a verifier fix.
    # The owner queue deduplicates against observed accepted evidence before requesting work.
    write_json("validation.json", {"request_sha256": digest(raw), "verification_key": verification_key(d),
                                   "status": "validated" if run else "skipped_documentation_change",
                                   "changed_paths": sorted(changed)})
    outputs({"run": "1" if run else "0", "source_repository": d["source_repository"],
             "source_commit": d["source_commit"], "proof_path": d["proof_path"]})


def verify_source_bytes(d, data, mode="100644", actual_blob=None):
    require(mode == "100644", "proof must be a regular, nonexecutable Git blob")
    require(digest(data) == d["proof_sha256"], "proof SHA256 mismatch")
    require(blob_id(data) == d["proof_git_blob"], "proof Git blob mismatch")
    if actual_blob is not None:
        require(actual_blob == d["proof_git_blob"], "Git tree blob mismatch")


def check_fc_pins():
    head(FC, PINS["formal_conjectures_commit"])
    require((FC / "lean-toolchain").read_text().strip() == PINS["lean_toolchain"], "toolchain mismatch")
    manifest = read_json(FC / "lake-manifest.json")
    mathlib = [p for p in manifest["packages"] if p["name"] == "mathlib"]
    require(len(mathlib) == 1 and mathlib[0]["rev"] == PINS["mathlib_commit"] and
            mathlib[0]["url"] == "https://github.com/leanprover-community/mathlib4", "Mathlib pin mismatch")
    return manifest


def prepare():
    d = request()
    head(CHECKER, PINS["checker_commit"])
    head(SOURCE, d["source_commit"])
    for path, sha in CHECKER_HASHES.items():
        require(digest((CHECKER / path).read_bytes()) == sha, "official checker bytes changed: " + path)
    require(not git(CHECKER, "status", "--porcelain", "--untracked-files=no").stdout, "dirty checker checkout")
    catalog = read_json(CHECKER / "data/catalog.json")
    require(catalog["meta"]["upstreamCommit"] == PINS["formal_conjectures_commit"], "catalog FC pin mismatch")
    check_fc_pins()
    entry = git(SOURCE, "ls-tree", "HEAD", "--", d["proof_path"]).stdout.decode().strip()
    fields = entry.split(None, 3)
    require(len(fields) == 4 and fields[1] == "blob" and fields[3] == d["proof_path"], "missing Git proof blob")
    proof = git(SOURCE, "show", "HEAD:" + d["proof_path"]).stdout
    verify_source_bytes(d, proof, fields[0], fields[2])
    destination = CHECKER / d["proof_path"]
    destination.parent.mkdir(exist_ok=True)
    with destination.open("xb") as f:
        f.write(proof)
    (OUT / "source.lean").write_bytes(proof)
    write_json("provenance.json", {
        "scope": "fork_ci_verification", "upstream_acceptance_observed": False,
        "request": d, "verification_key": verification_key(d), "checker_sha256": CHECKER_HASHES,
        "catalog_sha256": digest((CHECKER / "data/catalog.json").read_bytes()),
        "fc_manifest_sha256": digest((FC / "lake-manifest.json").read_bytes()),
        "verifier_files_sha256": {p: digest((CONTROL / p).read_bytes()) for p in sorted(EXECUTABLE_PATHS)},
        "workflow_commit": os.environ.get("GITHUB_SHA"), "run_id": os.environ.get("GITHUB_RUN_ID"),
        "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "run_url": f"https://github.com/{os.environ.get('GITHUB_REPOSITORY')}/actions/runs/{os.environ.get('GITHUB_RUN_ID')}",
        "lean_num_threads": os.environ.get("LEAN_NUM_THREADS"),
    })
    lint = subprocess.run(["python3", "-I", "tools/lint.py", d["proof_path"], "data/catalog.json"],
                          cwd=CHECKER, capture_output=True)
    (OUT / "lint.json").write_bytes(lint.stdout)
    (OUT / "lint.stderr.log").write_bytes(lint.stderr)
    write_json("lint-exit.json", {"exit_code": lint.returncode})
    require(lint.returncode == 0, "official lint rejected the request; see lint.json")


def environment():
    manifest = check_fc_pins()
    require(not git(FC, "status", "--porcelain", "--untracked-files=no").stdout, "dirty FC before checking")
    packages = {}
    for p in manifest["packages"]:
        require(p["type"] == "git" and re.fullmatch(r"[A-Za-z0-9_]+", p["name"]), "unexpected pinned package")
        package = FC / ".lake/packages" / p["name"]
        packages[p["name"]] = head(package, p["rev"])
        require(not git(package, "status", "--porcelain", "--untracked-files=no").stdout, "dirty dependency: " + p["name"])
    elan = Path(os.environ["ELAN_HOME"]) / "bin"
    versions = {}
    for program in ("elan", "lean", "lake"):
        versions[program] = subprocess.check_output([str(elan / program), "--version"], cwd=FC, text=True).strip()
    require(re.search(r"\bversion 4\.33\.1(?:[, )])", versions["lean"]), "actual compiler is not Lean 4.33.1")
    write_json("environment.json", {"versions": versions, "packages": packages,
                                    "elan_bootstrap_commit": "3cc76985a1becb3c03cd65c1c5007e6f186ae474"})


def check():
    d = request()
    wrapper = OUT / "bin/lake"
    wrapper.parent.mkdir()
    shutil.copyfile(CONTROL / "research/math-fleet/verifier/lake-log.py", wrapper)
    wrapper.chmod(0o755)
    env = dict(os.environ, PATH=str(wrapper.parent) + os.pathsep + os.environ["PATH"],
               FLEET_REAL_LAKE=str(Path(os.environ["ELAN_HOME"]) / "bin/lake"), FLEET_EVIDENCE=str(OUT))
    argv = ["bash", "tools/check.sh", d["proof_path"], str(OUT / "verdict.json")]
    with (OUT / "checker.log").open("wb") as log:
        result = subprocess.run(argv, cwd=CHECKER, env=env, stdout=log, stderr=subprocess.STDOUT)
    write_json("checker-exit.json", {"argv": argv, "exit_code": result.returncode})
    return result.returncode


def expected_submission(d, source):
    # Independent byte comparison against the current official root-qualified guard protocol.
    target, theorem = d["target"], d["theorem"]
    root = ("type_of% @_root_." + target[len("type_of% @"):]) if target.startswith("type_of% @") else "_root_." + target
    skip = d.get("skipAxiomsOf") or []
    require(d["type"] not in {"statement", "reduction"}, "this adapter accepts proof files only")
    if skip:
        guard = f"example : _root_.{skip[0]} = _root_.OMA.answer → {root} := _root_.{theorem}"
        suffix = ("\n" + guard + "\n").encode() + (CHECKER / "tools/oma_audit.lean").read_bytes()
        suffix += ("\n#oma_axioms " + theorem + " skipping " + " ".join(skip) + "\n").encode()
    else:
        expected_type = "¬ (" + root + ")" if theorem.endswith(".disproof") else root
        guard = f"example : {expected_type} := _root_.{theorem}"
        suffix = ("\n" + guard + "\n#print axioms " + theorem + "\n").encode()
    return source + suffix, guard


def axioms_from_log(log, theorem):
    quoted = re.escape("'" + theorem + "'")
    reports = list(re.finditer(quoted + r"(?: does not depend on any axioms| depends on axioms: \[(.*?)\])", log, re.S))
    require(reports, "complete proof log contains no theorem axiom report")
    require(len(reports) == 1, "multiple or conflicting theorem axiom reports")
    m = reports[0]
    require((m.start() == 0 or log[m.start() - 1] == "\n") and
            (m.end() == len(log) or log[m.end()] in "\r\n"), "axiom report is not a complete output line")
    axioms = sorted({a.strip() for a in (m[1] or "").replace("\n", " ").split(",") if a.strip()})
    require(set(axioms) <= ALLOWED_AXIOMS, "forbidden transitive axioms in actual report")
    return axioms, m.group(0)


def finalize():
    result = {"status": "fault", "scope": "fork_ci_verification", "upstream_acceptance_observed": False,
              "new_mathematical_result_claimed": False, "finished_at": datetime.now(timezone.utc).isoformat()}
    try:
        validation = read_json(OUT / "validation.json")
        result["verification_key"] = validation["verification_key"]
        if validation["status"] == "skipped_documentation_change":
            result.update(status="skipped_documentation_change", reason="only nonexecutable documentation changed; no proof was checked")
        else:
            verdict = read_json(OUT / "verdict.json")
            code = read_json(OUT / "checker-exit.json")["exit_code"]
            result.update(official_checker_verdict=verdict.get("verdict"), checker_exit_code=code,
                          status=verdict.get("verdict", "fault"), reason=verdict.get("reason"))
            if verdict.get("verdict") == "accepted":
                require(code == 0, "accepted verdict with nonzero checker exit")
                lint = read_json(OUT / "lint.json")
                require(all(verdict.get(k) == v for k, v in lint.items()), "checker metadata changed after preflight lint")
                read_json(OUT / "environment.json")
                read_json(OUT / "provenance.json")
                if lint["imports"] != "Mathlib":
                    require(read_json(OUT / "build-invocation.json")["exit_code"] == 0, "import build did not finish successfully")
                    require((OUT / "build.log").is_file(), "missing full import build log")
                require(read_json(OUT / "proof-invocation.json")["exit_code"] == 0, "proof invocation did not finish successfully")
                d = request()
                verify_source_bytes(d, (OUT / "source.lean").read_bytes())
                require((CHECKER / d["proof_path"]).read_bytes() == (OUT / "source.lean").read_bytes(), "staged proof bytes changed")
                for path, sha in CHECKER_HASHES.items():
                    require(digest((CHECKER / path).read_bytes()) == sha, "checker changed during verification")
                expected, guard = expected_submission(lint, (OUT / "source.lean").read_bytes())
                require((OUT / "compiled-submission.lean").read_bytes() == expected, "actual compiled statement guard/source mismatch")
                (OUT / "guard.lean").write_text(guard + "\n")
                axioms, report = axioms_from_log((OUT / "proof.log").read_text(errors="replace"), verdict["theorem"])
                write_json("axioms.json", {"theorem": verdict["theorem"], "axioms": axioms, "actual_report": report})
                result.update(guard_bytes_verified=True, axioms=axioms)
    except Exception as error:
        result.update(status="fault", reason=str(error))
        if (OUT / "adapter-error.json").exists():
            result["adapter_error"] = read_json(OUT / "adapter-error.json")
    write_json("result.json", result)
    entries = [f"{digest(p.read_bytes())}  {p.relative_to(OUT)}" for p in sorted(OUT.rglob("*"))
               if p.is_file() and p.name != "SHA256SUMS"]
    (OUT / "SHA256SUMS").write_text("\n".join(entries) + "\n")
    if os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as f:
            f.write("## Math fleet verifier\n\n```json\n" + json.dumps(result, indent=2) + "\n```\n")
            f.write("\nThis fork run does not establish upstream acceptance or a new mathematical result.\n")


def main():
    command = sys.argv[1]
    if command == "gate":
        return 0 if read_json(OUT / "result.json")["status"] in {"accepted", "skipped_documentation_change"} else 1
    commands = {"validate": validate, "prepare": prepare, "environment": environment, "check": check, "finalize": finalize}
    try:
        return commands[command]() or 0
    except Exception as error:
        write_json("adapter-error.json", {"phase": command, "error": str(error)})
        print(f"{command}: {error}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
