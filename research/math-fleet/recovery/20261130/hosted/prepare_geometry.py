"""Build the pinned same-fork geometry dependencies and audit their helpers.

Run once on the isolated hosted runner after the existing environment pin check.
Uses GITHUB_WORKSPACE, OMA_FC and ELAN_HOME; no network bootstrap or publication.
The aggregate-counting request additionally builds its one pinned R3 dependency.
"""

from __future__ import annotations

from contextlib import contextmanager
from datetime import datetime, timezone
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import stat
import subprocess
import sys
import time
import tomllib

REPOSITORY = "tharunekam/open-math-agents"
SOURCE_COMMIT = "9022c04362ddea54f83818720ab39cf3251986c7"
FC_REPOSITORY = "google-deepmind/formal-conjectures"
FC_COMMIT = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB_COMMIT = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
BASE_ID = "Erdos827.erdos_827.variants.n_five_le.R1"
GEOMETRY_ID = BASE_ID + ".H3.R1"
COUNTING_ID = BASE_ID + ".H3.R3"
REDUCTIONS = (
    (BASE_ID, "b148a6f5eda651dda96e6687c9f37e4ff36b2f66"),
    (GEOMETRY_ID, "e23a6b8d42c153db20905ce35cf8bcd7a39c7c1f"),
)
HELPERS = ("Erdos827Fan.complete_block", "Erdos827Fan.radius_coloring")
COUNTING_REDUCTION = (COUNTING_ID, "c4bc6066d8748f3c38ba0e280c4bd90fac92d7f3")
COUNTING_HELPERS = ("OMA.DenseMany.shadow_budget", "OMA.DenseMany.pair_ordered_le",
                    "OMA.DenseMany.vertex_bound", "OMA.DenseMany.ex_vertex_le")
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
LIBRARY_STANZA = b'\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\n'
BUILD_TIMEOUT = 900
PROBE_TIMEOUT = 120
LOCK_TIMEOUT = 30

WORKSPACE = Path(os.environ.get("GITHUB_WORKSPACE", ".")).resolve()
SOURCE = WORKSPACE / "w08-source"
FC = Path(os.environ.get("OMA_FC", "/mnt/oma/fc")).resolve()
ELAN = Path(os.environ.get("ELAN_HOME", "/mnt/oma/elan")).resolve()
OUT = WORKSPACE / "helper-evidence"
GEOMETRY_OUT = OUT / "geometry"
LOCK = FC.parent / "runtime.lock"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def module_name(identifier):
    return "R_" + re.sub(r"[^A-Za-z0-9]", "_", identifier)


def write_json(name, value):
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / name).write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def regular_bytes(path, root):
    require(path.resolve().is_relative_to(root.resolve()), "file escapes its expected root")
    require(stat.S_ISREG(path.lstat().st_mode), "expected a regular file: " + path.name)
    return path.read_bytes()


def git_output(root, *args):
    result = subprocess.run(
        ["git", "-C", str(root), *args], stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=15,
    )
    # Do not echo arbitrary configuration values or command stderr into evidence.
    require(result.returncode == 0, "Git metadata read failed: " + args[0])
    return result.stdout


def allowed_origin(url, repository):
    return url in {
        "https://github.com/" + repository,
        "https://github.com/" + repository + ".git",
    }


def validate_checkout(root, repository, commit):
    require(root.is_dir(), "required checkout is absent")
    remotes = git_output(root, "remote").decode().splitlines()
    require(remotes == ["origin"], "checkout must have only its expected origin")
    for args in (("remote", "get-url", "--all", "origin"),
                 ("remote", "get-url", "--push", "--all", "origin")):
        urls = git_output(root, *args).decode().splitlines()
        require(len(urls) == 1 and allowed_origin(urls[0], repository),
                "checkout origin is not the permitted public repository")
    require(git_output(root, "rev-parse", "HEAD").decode().strip() == commit,
            "checkout commit mismatch: " + repository)


def checked_lakefile(base, current):
    original = tomllib.loads(base.decode("utf-8"))
    require(not any(lib.get("name") == "OMAReductions"
                    for lib in original.get("lean_lib", [])),
            "pinned base unexpectedly already defines OMAReductions")
    installed = base + LIBRARY_STANZA
    require(current in (base, installed), "unexpected lakefile.toml modification")
    parsed = tomllib.loads(installed.decode("utf-8"))
    libraries = [lib for lib in parsed.get("lean_lib", [])
                 if lib.get("name") == "OMAReductions"]
    require(libraries == [{"name": "OMAReductions", "globs": ["OMAReductions.+"]}],
            "unexpected OMAReductions configuration")
    return installed


def parse_axioms(log, declaration):
    pattern = (r"^'" + re.escape(declaration)
               + r"'(?: does not depend on any axioms| depends on axioms: \[([^\]]*)\])\r?$")
    matches = list(re.finditer(pattern, log, re.MULTILINE))
    require(len(matches) == 1, "missing or conflicting axiom report: " + declaration)
    axioms = sorted({name.strip() for name in (matches[0][1] or "")
                     .replace("\n", " ").split(",") if name.strip()})
    require(set(axioms) <= ALLOWED_AXIOMS, "forbidden axiom for " + declaration)
    return axioms


@contextmanager
def exclusive_runtime():
    require(LOCK.parent.is_dir(), "runtime directory is absent")
    require(not LOCK.is_symlink(), "runtime lock must not be a symlink")
    with LOCK.open("a") as lock:
        deadline = time.monotonic() + LOCK_TIMEOUT
        while True:
            try:
                fcntl.flock(lock.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
                break
            except BlockingIOError:
                if time.monotonic() >= deadline:
                    raise TimeoutError("exclusive runtime lock was busy for 30 seconds")
                time.sleep(0.1)
        try:
            yield
        finally:
            fcntl.flock(lock.fileno(), fcntl.LOCK_UN)


def run_logged(argv, log_path, timeout):
    env = os.environ.copy()
    # Lake supplies the paths of this exact package; inherited paths must not shadow it.
    env.pop("LEAN_PATH", None)
    env.pop("LEAN_SRC_PATH", None)
    env["ELAN_HOME"] = str(ELAN)
    env["LEAN_NUM_THREADS"] = "1"
    started = time.monotonic()
    result = {
        "command": argv, "cwd": str(FC), "timeout_seconds": timeout,
        "started_utc": datetime.now(timezone.utc).isoformat(),
        "log": str(log_path.relative_to(OUT)), "timed_out": False,
    }
    with log_path.open("w") as log:
        process = subprocess.Popen(
            argv, cwd=FC, env=env, stdin=subprocess.DEVNULL,
            stdout=log, stderr=subprocess.STDOUT, start_new_session=True,
        )
        try:
            result["exit_code"] = process.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            result["timed_out"] = True
            # Terminate the whole build tree so a timed-out Lake child cannot keep writing.
            try:
                os.killpg(process.pid, signal.SIGTERM)
            except ProcessLookupError:
                pass
            try:
                process.wait(timeout=5)
            except subprocess.TimeoutExpired:
                pass
            # The parent may have exited while a descendant ignored SIGTERM.
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            process.wait()
            result["exit_code"] = 124
    result["elapsed_seconds"] = round(time.monotonic() - started, 3)
    result["log_sha256"] = digest(log_path.read_bytes())
    return result


def prepare_geometry(record):
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY, "wrong workflow repository")
    prepared = json.loads(regular_bytes(OUT / "prepared.json", OUT))
    require(prepared["repository"] == REPOSITORY and
            prepared["review_commit"] == os.environ.get("GITHUB_SHA"),
            "prepared request provenance mismatch")
    counting = prepared.get("counting_dependencies", False)
    require(isinstance(counting, bool), "counting_dependencies must be Boolean")
    reductions = REDUCTIONS + ((COUNTING_REDUCTION,) if counting else ())
    helpers = HELPERS + (COUNTING_HELPERS if counting else ())
    record["counting_dependencies"] = counting
    require(not OUT.is_symlink() and not GEOMETRY_OUT.is_symlink(),
            "evidence directories must not be symlinks")
    require(not OUT.resolve().is_relative_to(FC) and
            not OUT.resolve().is_relative_to(SOURCE.resolve()),
            "evidence must be separate from dependency and source checkouts")
    validate_checkout(SOURCE, REPOSITORY, SOURCE_COMMIT)
    source_records = []
    sources = []
    for identifier, expected_blob in reductions:
        relative = Path("reductions") / (identifier + ".lean")
        data = regular_bytes(SOURCE / relative, SOURCE)
        data.decode("utf-8")
        require(git_blob(data) == expected_blob, "reduction Git blob mismatch: " + identifier)
        tracked = git_output(SOURCE, "ls-tree", SOURCE_COMMIT, "--", str(relative)).decode().strip()
        require(tracked == "100644 blob " + expected_blob + "\t" + str(relative),
                "reduction tree entry mismatch: " + identifier)
        destination = Path("OMAReductions") / (module_name(identifier) + ".lean")
        source_records.append({
            "source_path": str(relative), "source_commit": SOURCE_COMMIT,
            "git_blob": expected_blob, "sha256": digest(data), "bytes": len(data),
            "destination": str(FC / destination),
            "module": "OMAReductions." + module_name(identifier),
        })
        sources.append((destination, data))
    record["sources"] = source_records
    GEOMETRY_OUT.mkdir(parents=True, exist_ok=True)
    evidence_sources = GEOMETRY_OUT / "sources"
    require(not evidence_sources.is_symlink(), "evidence source directory must not be a symlink")
    evidence_sources.mkdir(exist_ok=True)
    for destination, data in sources:
        target = evidence_sources / destination.name
        if target.exists():
            require(regular_bytes(target, GEOMETRY_OUT) == data, "conflicting evidence source")
        else:
            with target.open("xb") as output:
                output.write(data)
    write_json("geometry-environment.json", record)

    with exclusive_runtime():
        record["exclusive_runtime_lock"] = str(LOCK)
        validate_checkout(FC, FC_REPOSITORY, FC_COMMIT)
        changes = set(git_output(FC, "diff", "--name-only", "HEAD").decode().splitlines())
        require(changes <= {"lakefile.toml"}, "unexpected modified dependency source")
        original_lakefile = git_output(FC, "show", FC_COMMIT + ":lakefile.toml")
        current_lakefile = regular_bytes(FC / "lakefile.toml", FC)
        installed_lakefile = checked_lakefile(original_lakefile, current_lakefile)
        manifest_bytes = regular_bytes(FC / "lake-manifest.json", FC)
        require(manifest_bytes == git_output(FC, "show", FC_COMMIT + ":lake-manifest.json"),
                "dependency manifest differs from the pinned package")
        require(regular_bytes(FC / "lean-toolchain", FC).decode().strip()
                == "leanprover/lean4:v4.33.1", "toolchain pin mismatch")
        packages = []
        for package in json.loads(manifest_bytes)["packages"]:
            require(re.fullmatch(r"[A-Za-z0-9_-]+", package["name"]), "unsafe package name")
            actual = git_output(FC / ".lake/packages" / package["name"],
                                "rev-parse", "HEAD").decode().strip()
            require(actual == package["rev"], "package revision mismatch: " + package["name"])
            packages.append({"name": package["name"], "commit": actual})
        require(any(p["name"] == "mathlib" and p["commit"] == MATHLIB_COMMIT for p in packages),
                "Mathlib revision mismatch")
        versions = {}
        for program in ("lean", "lake"):
            versions[program] = subprocess.check_output(
                [str(ELAN / "bin" / program), "--version"], cwd=FC,
                text=True, stderr=subprocess.STDOUT, timeout=30,
            ).strip()
        require("version 4.33.1," in versions["lean"] and
                "commit " + LEAN_COMMIT + "," in versions["lean"], "actual Lean version mismatch")
        record.update(packages=packages, versions=versions,
                      manifest_sha256=digest(manifest_bytes),
                      lakefile_base_sha256=digest(original_lakefile),
                      lakefile_installed_sha256=digest(installed_lakefile))

        library = FC / "OMAReductions"
        require(not library.is_symlink(), "generated library must not be a symlink")
        library.mkdir(exist_ok=True)
        expected_names = {path.name for path, _ in sources}
        require({path.name for path in library.iterdir()} <= expected_names,
                "isolated OMAReductions contains unexpected files")
        for relative, data in sources:
            destination = FC / relative
            if destination.exists():
                require(regular_bytes(destination, FC) == data, "generated reduction already differs")
            else:
                with destination.open("xb") as output:
                    output.write(data)
        if current_lakefile != installed_lakefile:
            (FC / "lakefile.toml").write_bytes(installed_lakefile)
        require(regular_bytes(FC / "lakefile.toml", FC) == installed_lakefile,
                "generated library configuration was not retained")
        record["stage"] = "building"
        write_json("geometry-environment.json", record)
        target = "OMAReductions." + module_name(GEOMETRY_ID)
        targets = [target]
        if counting:
            targets.append("OMAReductions." + module_name(COUNTING_ID))
        record["build_targets"] = targets
        record["build"] = run_logged(
            [str(ELAN / "bin/lake"), "build", *targets],
            GEOMETRY_OUT / "build.log", BUILD_TIMEOUT,
        )
        write_json("geometry-environment.json", record)
        require(record["build"]["exit_code"] == 0, "pinned geometry module build failed")
        require(regular_bytes(FC / "lake-manifest.json", FC) == manifest_bytes,
                "dependency manifest changed during build")
        for source_record, (relative, data) in zip(source_records, sources):
            require(regular_bytes(FC / relative, FC) == data, "reduction source changed during build")
            compiled = FC / ".lake/build/lib/lean" / relative.with_suffix(".olean")
            compiled_data = regular_bytes(compiled, FC)
            require(compiled_data, "empty compiled dependency")
            source_record["olean_path"] = str(compiled)
            source_record["olean_sha256"] = digest(compiled_data)

        probe = GEOMETRY_OUT / "W08GeometryDependencyProbe.lean"
        probe_bytes = ("".join("import " + name + "\n" for name in targets) + "\n" + "".join(
            "#print axioms _root_." + declaration + "\n" for declaration in helpers
        )).encode()
        if probe.exists():
            require(regular_bytes(probe, GEOMETRY_OUT) == probe_bytes, "conflicting axiom probe source")
        else:
            with probe.open("xb") as output:
                output.write(probe_bytes)
        record["probe_source_sha256"] = digest(probe_bytes)
        record["stage"] = "probing_imported_helpers"
        write_json("geometry-environment.json", record)
        record["probe"] = run_logged(
            [str(ELAN / "bin/lake"), "env", "lean", "-R", str(GEOMETRY_OUT), str(probe)],
            GEOMETRY_OUT / "axioms.log", PROBE_TIMEOUT,
        )
        write_json("geometry-environment.json", record)
        require(record["probe"]["exit_code"] == 0, "imported geometric helper axiom probe failed")
        require(regular_bytes(probe, GEOMETRY_OUT) == probe_bytes, "axiom probe source changed")
        log = (GEOMETRY_OUT / "axioms.log").read_text(errors="replace")
        record["helper_axioms"] = {name: parse_axioms(log, name) for name in helpers}
        record["probe_status"] = "kernel_checked"
        record["status"] = "built"
        record["stage"] = "complete"
        write_json("geometry-environment.json", record)
        print("Built pinned dependencies;", len(helpers), "imported helper axiom reports passed.")


def main():
    record = {
        "schema_version": 1, "status": "preparing", "stage": "validating_sources",
        "purpose": "research_helper_geometry_dependencies",
        "repository": REPOSITORY, "source_commit": SOURCE_COMMIT,
        "formal_conjectures_repository": FC_REPOSITORY,
        "formal_conjectures_commit": FC_COMMIT, "mathlib_commit": MATHLIB_COMMIT,
        "lean_toolchain": "leanprover/lean4:v4.33.1", "lean_commit": LEAN_COMMIT,
        "source_root": str(SOURCE), "dependency_root": str(FC),
        "review_commit": os.environ.get("GITHUB_SHA"),
        "run_id": os.environ.get("GITHUB_RUN_ID"),
        "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "official_checked": False, "catalog_obligation_closed": False,
        "new_submission": False,
    }
    try:
        require(len(sys.argv) == 1, "this hosted script takes no arguments")
        prepare_geometry(record)
    except Exception as error:
        fault = {"error_type": type(error).__name__, "reason": str(error)}
        record.update(status="failed", fault=fault)
        write_json("geometry-environment.json", record)
        write_json("fault-geometry.json", fault)
        print(type(error).__name__ + ": " + str(error), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
