#!/usr/bin/env python3
"""Hash-bound helper compilation. This is not an official catalog checker."""
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import signal
import subprocess
import sys
from datetime import datetime, timezone

REPOSITORY = "tharunekam/open-math-agents"
BRANCH = "refs/heads/research/math-fleet/w02"
PREFIX = "research/math-fleet/workers/w02/color-cover-verifier/"
REQUEST_PATH = PREFIX + "request.json"
WORKFLOW_PATH = ".github/workflows/math-fleet-w02-color-cover.yml"
EXECUTABLE_PATHS = {WORKFLOW_PATH, PREFIX + "verify.py", REQUEST_PATH}
PINS = {
    "formal_conjectures_repository": "google-deepmind/formal-conjectures",
    "formal_conjectures_commit": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
    "mathlib_commit": "0df444a360eaa60ab8c11dca51a86af692955474",
    "lean_toolchain": "leanprover/lean4:v4.33.1",
    "lean_commit": "819816b2e0a3bf405af45ae5c7af2491d8f5bee6",
}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
MAX_SOURCE_BYTES, MAX_GUARD_BYTES, MAX_BATCH_BYTES = 262144, 65536, 1048576
COMPILE_TIMEOUT = 600
NAME = r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*"
ROOT = Path(os.environ.get("GITHUB_WORKSPACE", ".")).absolute()
CONTROL, FC, SOURCE = (ROOT / p for p in ("control", "fc", "helper-source.git"))
OUT = ROOT / "helper-evidence"


class Rejected(ValueError):
    """The exact source violates the helper proof policy."""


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


def read_json(path):
    return json.loads(Path(path).read_bytes(), object_pairs_hook=no_duplicates)


def write_json(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def exact_keys(value, keys, where):
    require(type(value) is dict and set(value) == set(keys), where + ": unexpected or missing fields")


def valid_hex(value, length):
    return type(value) is str and re.fullmatch(r"[0-9a-f]{%d}" % length, value) is not None


def validate_ref(ref):
    exact_keys(ref, ("commit", "path", "git_blob", "sha256"), "file reference")
    for key, size in (("commit", 40), ("git_blob", 40), ("sha256", 64)):
        require(valid_hex(ref[key], size), "invalid " + key)
    path = ref["path"]
    require(type(path) is str and len(path) <= 512 and path.isascii(), "invalid file path")
    require(re.fullmatch(r"research/math-fleet/workers/w(?:0[1-9]|10)/[A-Za-z0-9_./-]+\.lean", path),
            "file must be a Lean file inside a canonical worker directory")
    require(str(PurePosixPath(path)) == path and all(p not in (".", "..") for p in path.split("/")),
            "noncanonical file path")


def validate_request(raw):
    require(len(raw) <= 32768, "request exceeds 32768 bytes")
    data = json.loads(raw, object_pairs_hook=no_duplicates)
    exact_keys(data, ("schema_version", "request_id", "purpose", "source_repository", "helpers"), "request")
    require(type(data["schema_version"]) is int and data["schema_version"] == 1, "unsupported schema")
    require(type(data["request_id"]) is str and re.fullmatch(r"[a-z0-9][a-z0-9-]{0,79}", data["request_id"]),
            "invalid request_id")
    require(data["purpose"] == "kernel_helper", "purpose must be kernel_helper")
    require(data["source_repository"] == REPOSITORY, "foreign source repository")
    require(type(data["helpers"]) is list and 1 <= len(data["helpers"]) <= 4, "batch must contain 1 to 4 helpers")
    ids, identities = set(), set()
    for item in data["helpers"]:
        exact_keys(item, ("id", "source", "guard", "declarations"), "helper")
        require(type(item["id"]) is str and re.fullmatch(r"[a-z][a-z0-9-]{0,63}", item["id"]), "invalid helper id")
        require(item["id"] not in ids, "duplicate helper id")
        ids.add(item["id"])
        validate_ref(item["source"])
        validate_ref(item["guard"])
        require(item["source"]["path"] != item["guard"]["path"], "guard must be a separate file")
        require(item["source"]["sha256"] != item["guard"]["sha256"], "guard must have separate bytes")
        identity = (item["source"]["sha256"], item["guard"]["sha256"])
        require(identity not in identities, "duplicate source/guard pair")
        identities.add(identity)
        decls = item["declarations"]
        require(type(decls) is list and 1 <= len(decls) <= 32, "helper must name 1 to 32 declarations")
        names = set()
        for decl in decls:
            exact_keys(decl, ("name", "guard_name"), "declaration")
            for name in decl.values():
                require(type(name) is str and len(name) <= 240 and re.fullmatch(NAME, name), "invalid declaration name")
                require(not name.startswith("_root_.") and name not in names, "duplicate or noncanonical declaration")
                names.add(name)
    require(sum(len(h["declarations"]) for h in data["helpers"]) <= 64, "too many declarations in batch")
    return data


def verification_key(data):
    # Labels and commits do not manufacture new work from identical source/guard bytes.
    helpers = [{k: h[k] for k in ("declarations",)} | {
        role: {k: h[role][k] for k in ("path", "sha256")} for role in ("source", "guard")}
        for h in data["helpers"]]
    return digest(json.dumps({"pins": PINS, "helpers": helpers}, sort_keys=True, separators=(",", ":")).encode())


def git(repo, *args, check=True):
    return subprocess.run(["git", "-c", "protocol.file.allow=never", "-C", str(repo), *args],
                          check=check, capture_output=True, timeout=180)


def verify_head(repo, expected):
    require(git(repo, "rev-parse", "HEAD").stdout.decode().strip() == expected, "checkout commit mismatch")


def request():
    return validate_request((OUT / "request.json").read_bytes())


def validate_event(event, env, commit, parents):
    require(env.get("GITHUB_EVENT_NAME") == "push", "wrong workflow event")
    require(env.get("GITHUB_REPOSITORY") == REPOSITORY and event.get("repository", {}).get("full_name") == REPOSITORY,
            "wrong workflow repository")
    require(env.get("GITHUB_REF") == BRANCH and event.get("ref") == BRANCH, "wrong workflow branch")
    require(valid_hex(commit, 40) and env.get("GITHUB_SHA") == commit and event.get("after") == commit,
            "workflow/event commit mismatch")
    require(event.get("forced") is False and event.get("deleted") is False, "forced/deleted push refused")
    require(len(parents) == 1 and event.get("before") == parents[0], "push must contain exactly one nonmerge commit")


def validate():
    OUT.mkdir(parents=True, exist_ok=True)
    raw = (CONTROL / REQUEST_PATH).read_bytes()
    data = validate_request(raw)
    (OUT / "request.json").write_bytes(raw)
    commit = git(CONTROL, "rev-parse", "HEAD").stdout.decode().strip()
    parents = git(CONTROL, "show", "-s", "--format=%P", "HEAD").stdout.decode().strip().split()
    validate_event(read_json(os.environ["GITHUB_EVENT_PATH"]), os.environ, commit, parents)
    changed = set(git(CONTROL, "diff", "--name-only", parents[0], commit).stdout.decode().splitlines())
    require(all(p == WORKFLOW_PATH or p.startswith(PREFIX) for p in changed), "request commit changes unrelated paths")
    run = bool(changed & EXECUTABLE_PATHS)
    write_json(OUT / "validation.json", {"status": "validated" if run else "skipped_documentation_change",
               "verification_key": verification_key(data), "request_sha256": digest(raw), "changed_paths": sorted(changed),
               "workflow_commit": commit, "run_id": os.environ.get("GITHUB_RUN_ID"),
               "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT")})
    with open(os.environ["GITHUB_OUTPUT"], "a") as out:
        out.write("run=" + ("1" if run else "0") + "\n")


def verify_blob(ref, raw, mode, actual_blob, limit):
    require(mode == "100644", "input must be a regular nonexecutable Git file")
    require(0 < len(raw) <= limit, "input exceeds byte limit or is empty")
    require(actual_blob == ref["git_blob"] == blob_id(raw), "input Git blob mismatch")
    require(digest(raw) == ref["sha256"], "input SHA256 mismatch")
    raw.decode("utf-8")
    require(b"\0" not in raw and not raw.startswith(b"\xef\xbb\xbf"), "NUL/BOM input refused")


def stripped_comments(text):
    # A conservative lexical policy check, not a Lean parser or hostile-code sandbox.
    result, i, depth, quoted = [], 0, 0, False
    while i < len(text):
        pair = text[i:i + 2]
        if depth:
            if pair == "/-":
                depth += 1; result.extend("  "); i += 2; continue
            if pair == "-/":
                depth -= 1; result.extend("  "); i += 2; continue
            result.append("\n" if text[i] == "\n" else " "); i += 1; continue
        if not quoted and pair == "/-":
            depth = 1; result.extend("  "); i += 2; continue
        if not quoted and pair == "--":
            end = text.find("\n", i)
            end = len(text) if end < 0 else end
            result.extend(" " * (end - i)); i = end; continue
        char = text[i]
        result.append(char); i += 1
        if quoted and char == "\\" and i < len(text):
            result.append(text[i]); i += 1
        elif char == '"':
            quoted = not quoted
    require(depth == 0 and not quoted, "unterminated comment/string")
    return "".join(result)


def check_source_policy(raw, role):
    text = stripped_comments(raw.decode("utf-8"))
    blocked = r"\b(?:sorry|sorryAx|admit|axiom|native_decide|unsafe|run_cmd|run_elab|run_tac|elab|macro|syntax|initialize|implemented_by|extern)\b|#"
    match = re.search(blocked, text)
    if match:
        raise Rejected(f"{role}: forbidden token {match.group(0)!r} at line {text[:match.start()].count(chr(10)) + 1}")
    imports = re.findall(r"^\s*import\s+([^\n]+)", text, re.M)
    if role == "guard":
        require(not imports, "guard must not import modules")
    else:
        require(imports, "helper must explicitly import Mathlib")
        require(all(re.fullmatch(r"Mathlib(?:\.[A-Za-z0-9_]+)*", name)
                    for line in imports for name in line.split()), "only Mathlib imports are supported")
    return text


def assembled_bytes(item, source, guard):
    check_source_policy(source, "source")
    guard_code = check_source_policy(guard, "guard")
    guard_code = re.sub(r'"(?:\\.|[^"\\])*"', '""', guard_code)
    for decl in item["declarations"]:
        require(re.search(r"@?_root_\." + re.escape(decl["name"]) + r"(?![A-Za-z0-9_'.])", guard_code),
                "guard lacks root-qualified source reference: " + decl["name"])
    names = [decl[key] for decl in item["declarations"] for key in ("name", "guard_name")]
    audit = "\n".join("#print axioms _root_." + name for name in names) + "\n"
    return source + b"\n\n" + guard + b"\n\n" + audit.encode(), audit.encode()


def input_entry(item, assembled):
    return {"id": item["id"], "source": item["source"], "guard": item["guard"],
            "declarations": item["declarations"], "assembled_sha256": digest(assembled)}


def verify_provenance(raw, validation, provenance, actual_inputs):
    data = validate_request(raw)
    require(digest(raw) == validation["request_sha256"], "exact validated request bytes changed")
    require(verification_key(data) == validation["verification_key"] == provenance["verification_key"],
            "verification identity changed")
    require(provenance["purpose"] == "kernel_helper" and provenance["pins"] == PINS, "provenance pin/purpose mismatch")
    require(provenance["inputs"] == actual_inputs, "exact input provenance mismatch")


def fetch_blob(ref, limit):
    entry = git(SOURCE, "ls-tree", "-z", ref["commit"], "--", ref["path"]).stdout
    require(entry.endswith(b"\0") and entry.count(b"\0") == 1, "missing or ambiguous source path")
    metadata, path = entry[:-1].split(b"\t", 1)
    mode, kind, actual_blob = metadata.decode().split()
    require(kind == "blob" and path.decode() == ref["path"], "source tree path/type mismatch")
    require(mode == "100644", "source is not a regular nonexecutable file")
    require(int(git(SOURCE, "cat-file", "-s", actual_blob).stdout) <= limit, "Git blob exceeds byte limit")
    raw = git(SOURCE, "cat-file", "blob", actual_blob).stdout
    verify_blob(ref, raw, mode, actual_blob, limit)
    return raw


def prepare():
    data = request()
    check_fc_pins()
    SOURCE.mkdir()
    git(SOURCE, "init", "--bare", "-q")
    git(SOURCE, "remote", "add", "origin", "https://github.com/" + REPOSITORY + ".git")
    git(SOURCE, "config", "remote.origin.promisor", "true")
    git(SOURCE, "config", "remote.origin.partialclonefilter", "blob:none")
    commits = sorted({h[role]["commit"] for h in data["helpers"] for role in ("source", "guard")})
    for commit in commits:
        git(SOURCE, "fetch", "--no-tags", "--depth=1", "--filter=blob:none", "origin", commit)
        require(git(SOURCE, "rev-parse", "--verify", commit + "^{commit}").stdout.decode().strip() == commit,
                "source commit does not resolve exactly")
    total, entries = 0, []
    for item in data["helpers"]:
        directory = OUT / item["id"]
        directory.mkdir()
        source = fetch_blob(item["source"], MAX_SOURCE_BYTES)
        guard = fetch_blob(item["guard"], MAX_GUARD_BYTES)
        total += len(source) + len(guard)
        require(total <= MAX_BATCH_BYTES, "batch byte limit exceeded")
        (directory / "source.lean").write_bytes(source)
        (directory / "guard.lean").write_bytes(guard)
        assembled, audit = assembled_bytes(item, source, guard)
        (directory / "assembled.lean").write_bytes(assembled)
        (directory / "audit.lean").write_bytes(audit)
        entries.append(input_entry(item, assembled))
    write_json(OUT / "provenance.json", {"purpose": "kernel_helper", "inputs": entries, "pins": PINS,
               "verification_key": verification_key(data), "adapter_sha256": digest(Path(__file__).read_bytes()),
               "workflow_sha256": digest((CONTROL / WORKFLOW_PATH).read_bytes())})


def check_fc_pins():
    verify_head(FC, PINS["formal_conjectures_commit"])
    require(not git(FC, "status", "--porcelain", "--untracked-files=no").stdout, "dirty formal-conjectures checkout")
    require((FC / "lean-toolchain").read_text().strip() == PINS["lean_toolchain"], "toolchain pin mismatch")
    manifest = read_json(FC / "lake-manifest.json")
    mathlib = [p for p in manifest["packages"] if p["name"] == "mathlib"]
    require(len(mathlib) == 1 and mathlib[0]["rev"] == PINS["mathlib_commit"] and
            mathlib[0]["url"] == "https://github.com/leanprover-community/mathlib4", "Mathlib pin mismatch")
    return manifest


def environment_record():
    manifest = check_fc_pins()
    packages = {}
    for package in manifest["packages"]:
        require(package["type"] == "git" and re.fullmatch(r"[A-Za-z0-9_]+", package["name"])
                and valid_hex(package["rev"], 40), "invalid pinned dependency")
        path = FC / ".lake/packages" / package["name"]
        verify_head(path, package["rev"])
        require(not git(path, "status", "--porcelain", "--untracked-files=no").stdout, "dirty dependency: " + package["name"])
        packages[package["name"]] = package["rev"]
    elan = Path(os.environ["ELAN_HOME"]) / "bin"
    versions = {name: subprocess.check_output([str(elan / name), "--version"], cwd=FC, text=True, timeout=30).strip()
                for name in ("elan", "lean", "lake")}
    require(re.search(r"\bversion 4\.33\.1(?:[, )])", versions["lean"]), "actual Lean version mismatch")
    require(PINS["lean_commit"] in versions["lean"], "actual Lean compiler commit mismatch")
    return {"versions": versions, "packages": packages, "pins": PINS,
            "fc_manifest_sha256": digest((FC / "lake-manifest.json").read_bytes())}


def environment():
    write_json(OUT / "environment.json", environment_record())


def check():
    read_json(OUT / "environment.json")
    failed = False
    for item in request()["helpers"]:
        directory = OUT / item["id"]
        argv = [str(Path(os.environ["ELAN_HOME"]) / "bin/lake"), "env", "lean", str(directory / "assembled.lean")]
        timed_out = False
        with (directory / "compile.log").open("wb") as log:
            process = subprocess.Popen(argv, cwd=FC, stdout=log, stderr=subprocess.STDOUT, start_new_session=True)
            try:
                code = process.wait(timeout=COMPILE_TIMEOUT)
            except subprocess.TimeoutExpired:
                timed_out = True
                os.killpg(process.pid, signal.SIGTERM)
                try:
                    code = process.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    os.killpg(process.pid, signal.SIGKILL)
                    code = process.wait()
        write_json(directory / "invocation.json", {"argv": argv, "cwd": str(FC), "exit_code": code,
                   "timed_out": timed_out, "timeout_seconds": COMPILE_TIMEOUT})
        failed |= code != 0 or timed_out
    return int(failed)


def parse_axioms(log, names):
    expression = r"^'(" + NAME + r")'(?: does not depend on any axioms| depends on axioms: \[([^\]]*)\])\r?$"
    reports = list(re.finditer(expression, log, re.M))
    require(len(reports) == len(names), "missing or extra axiom reports")
    found = {}
    for match in reports:
        name = match[1]
        require(name in names and name not in found, "unexpected or duplicate axiom report: " + name)
        axioms = sorted(set((match[2] or "").replace("\n", " ").replace("\r", " ").replace(",", " ").split()))
        if not set(axioms) <= ALLOWED_AXIOMS:
            raise Rejected("forbidden transitive axioms for " + name + ": " + ", ".join(axioms))
        found[name] = {"axioms": axioms, "actual_report": match[0]}
    require(set(found) == set(names), "missing named axiom report")
    return found


def assess_helper(item, directory):
    source, guard = ((directory / (role + ".lean")).read_bytes() for role in ("source", "guard"))
    for role, raw, limit in (("source", source, MAX_SOURCE_BYTES), ("guard", guard, MAX_GUARD_BYTES)):
        verify_blob(item[role], raw, "100644", item[role]["git_blob"], limit)
    expected, audit = assembled_bytes(item, source, guard)
    require((directory / "assembled.lean").read_bytes() == expected, "actual compiled source/guard bytes differ")
    require((directory / "audit.lean").read_bytes() == audit, "audit suffix bytes differ")
    invocation = read_json(directory / "invocation.json")
    code = invocation["exit_code"]
    require(type(code) is int and type(invocation["timed_out"]) is bool, "invalid compiler evidence")
    expected_argv = [str(Path(os.environ["ELAN_HOME"]) / "bin/lake"), "env", "lean", str(directory / "assembled.lean")]
    require(invocation["argv"] == expected_argv and invocation["cwd"] == str(FC)
            and invocation["timeout_seconds"] == COMPILE_TIMEOUT, "actual compiler invocation mismatch")
    log = (directory / "compile.log").read_text(errors="strict")
    result = {"id": item["id"], "compiler_exit_code": code, "assembled_sha256": digest(expected),
              "declarations": item["declarations"], "log": item["id"] + "/compile.log"}
    if invocation["timed_out"] or code < 0 or code > 1:
        return result | {"status": "fault", "reason": "compiler interrupted or timed out; no kernel verdict"}
    if code != 0:
        return result | {"status": "rejected", "reason": "compiler returned nonzero; inspect complete compile.log"}
    names = [decl[key] for decl in item["declarations"] for key in ("name", "guard_name")]
    axioms = parse_axioms(log, names)
    write_json(directory / "axioms.json", axioms)
    return result | {"status": "kernel_checked", "source_guard_bytes_verified": True, "axioms": axioms}


def finalize():
    result = {"status": "fault", "purpose": "kernel_helper", "official_checked": False,
              "catalog_acceptance": False, "new_mathematical_result_claimed": False,
              "finished_at": datetime.now(timezone.utc).isoformat(), "helpers": []}
    try:
        validation = read_json(OUT / "validation.json")
        result.update({k: validation[k] for k in ("verification_key", "workflow_commit", "run_id", "run_attempt")})
        if validation["status"] == "skipped_documentation_change":
            result.update(status="skipped_documentation_change", reason="no helper compiled")
        else:
            if (OUT / "adapter-error.json").exists():
                error = read_json(OUT / "adapter-error.json")
                if error.get("classification") == "rejected":
                    raise Rejected(error["error"])
            raw_request = (OUT / "request.json").read_bytes()
            data = validate_request(raw_request)
            provenance = read_json(OUT / "provenance.json")
            actual_inputs = []
            for item in data["helpers"]:
                directory = OUT / item["id"]
                assembled, _ = assembled_bytes(item, (directory / "source.lean").read_bytes(),
                                                (directory / "guard.lean").read_bytes())
                actual_inputs.append(input_entry(item, assembled))
            verify_provenance(raw_request, validation, provenance, actual_inputs)
            require(provenance["adapter_sha256"] == digest(Path(__file__).read_bytes()) and
                    provenance["workflow_sha256"] == digest((CONTROL / WORKFLOW_PATH).read_bytes()),
                    "verifier implementation changed during checking")
            before = read_json(OUT / "environment.json")
            after = environment_record()
            write_json(OUT / "environment-after.json", after)
            require(before == after, "compiler/dependency identities changed during checking")
            for item in data["helpers"]:
                try:
                    outcome = assess_helper(item, OUT / item["id"])
                except Exception as error:
                    outcome = {"id": item["id"], "status": "rejected" if isinstance(error, Rejected) else "fault",
                               "reason": str(error)}
                result["helpers"].append(outcome)
            states = {h["status"] for h in result["helpers"]}
            result["status"] = "fault" if "fault" in states else "rejected" if "rejected" in states else "kernel_checked"
    except Exception as error:
        result.update(status="rejected" if isinstance(error, Rejected) else "fault", reason=str(error))
    if (OUT / "adapter-error.json").exists():
        result["adapter_error"] = read_json(OUT / "adapter-error.json")
        if result["status"] in ("kernel_checked", "skipped_documentation_change"):
            result.update(status="fault", reason="adapter reported an earlier failure")
    write_json(OUT / "result.json", result)
    paths = [p for p in sorted(OUT.rglob("*")) if p.is_file() and p.name != "SHA256SUMS"]
    (OUT / "SHA256SUMS").write_text("".join(f"{digest(p.read_bytes())}  {p.relative_to(OUT)}\n" for p in paths))
    if os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as out:
            out.write("## Kernel helper verification\n\n```json\n" + json.dumps(result, indent=2) + "\n```\n")
            out.write("\nThis checks only the named helper statements. It is not official checking or catalog acceptance.\n")


def main():
    phase = sys.argv[1] if len(sys.argv) == 2 else ""
    if phase == "gate":
        return 0 if read_json(OUT / "result.json")["status"] in ("kernel_checked", "skipped_documentation_change") else 1
    commands = {"validate": validate, "prepare": prepare, "environment": environment, "check": check, "finalize": finalize}
    try:
        require(phase in commands, "unknown adapter phase")
        return commands[phase]() or 0
    except Exception as error:
        write_json(OUT / "adapter-error.json", {"phase": phase, "error": str(error),
                   "classification": "rejected" if isinstance(error, Rejected) else "fault"})
        print(f"{phase}: {error}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
