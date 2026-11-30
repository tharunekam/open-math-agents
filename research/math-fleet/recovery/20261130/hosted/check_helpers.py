"""Exact-byte, helper-only Lean checks. No catalogue checker or publication."""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import time

REPOSITORY = "tharunekam/open-math-agents"
W08_COMMIT = "9022c04362ddea54f83818720ab39cf3251986c7"
FC_COMMIT = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB_COMMIT = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
MODULE_TIMEOUT = 300
GEOMETRY_CORE = {"W08Multiplicity", "W08FaceClosure", "W08PairAggregation",
                 "W08GeometryBridge"}
GEOMETRY_EXTENSIONS = {"W08Parallelogram", "W08FanMultiplicity", "W08EnhancedBudget"}
COUNTING_EXTENSIONS = {"W08TriBound12", "W08CountSupport", "W08DensePairs",
                       "W08AggregateBudget"}
COUNTING_OPTIONAL = {"W08HyperbolaSupport"}
CONIC_RADIUS_MODULES = {"W08HyperbolaSupport", "W08ConicRadius"}
CONIC_RADIUS_OPTIONAL = {"W08ConicNormalization", "W08ConicTransfer"}
CONIC_CAP_IMPORTS = {
    "W08ConicOrder": [],
    "W08SevenOrder": [],
    "W08ConicSeven": ["W08ConicOrder", "W08SevenOrder"],
    "W08ConicScale": ["W08ConicOrder"],
    "W08ConicSelection": [],
    "W08ConicNineteenSelection": ["W08ConicSelection"],
    "W08OrderedParameters": [],
    "W08HyperbolaSupport": [],
    "W08ConicRadius": ["W08HyperbolaSupport"],
    "W08ConicNormalization": ["W08HyperbolaSupport"],
    "W08ConicTransfer": ["W08ConicRadius", "W08ConicNormalization"],
    "W08ConicCap": [
        "W08ConicTransfer", "W08ConicScale", "W08ConicSeven",
        "W08ConicNineteenSelection", "W08OrderedParameters",
    ],
    "W08ConicFanCap": ["W08ConicCap"],
}
# Stage comes from reviewed module names and propagates through local imports.
GEOMETRY_MODULES = {
    "W08GeometryBridge", "W08Parallelogram", "W08FanMultiplicity",
    "W08CountSupport", "W08DensePairs", "W08AggregateBudget", "W08HyperbolaSupport",
    "W08ConicRadius", "W08ConicNormalization", "W08ConicTransfer",
    "W08ConicCap", "W08ConicFanCap",
}
BASE_REDUCTION = "Erdos827.erdos_827.variants.n_five_le.R1"
GEOMETRY_BLOBS = {
    BASE_REDUCTION: "b148a6f5eda651dda96e6687c9f37e4ff36b2f66",
    BASE_REDUCTION + ".H3.R1": "e23a6b8d42c153db20905ce35cf8bcd7a39c7c1f",
}
COUNTING_BLOB = "c4bc6066d8748f3c38ba0e280c4bd90fac92d7f3"
WORKSPACE = Path(os.environ.get("GITHUB_WORKSPACE", ".")).resolve()
REVIEW = WORKSPACE / "review"
ORIGINAL = WORKSPACE / "w08-source"
OUT = WORKSPACE / "helper-evidence"
FC = Path(os.environ.get("OMA_FC", "/mnt/oma/fc"))
ELAN = Path(os.environ.get("ELAN_HOME", "/mnt/oma/elan"))
REQUEST = REVIEW / "research/math-fleet/recovery/20261130/hosted/request.json"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def write_json(name, value):
    OUT.mkdir(parents=True, exist_ok=True)
    target = OUT / name
    temporary = OUT / (name + ".tmp")
    temporary.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    temporary.replace(target)


def read_json(name):
    return json.loads((OUT / name).read_text())


def git_head(path):
    return subprocess.check_output(
        ["git", "-C", str(path), "rev-parse", "HEAD"], text=True
    ).strip()


def source_bytes(root, path, sha256):
    rel = Path(path)
    require(not rel.is_absolute() and ".." not in rel.parts, "unsafe source path")
    require(path.startswith("research/math-fleet/"), "source outside math-fleet")
    source = root / rel
    require(not source.is_symlink(), "source must be a regular file")
    require(source.resolve().is_relative_to(root.resolve()), "source escapes checkout")
    data = source.read_bytes()
    require(digest(data) == sha256, "source SHA256 mismatch: " + path)
    data.decode("utf-8")
    return data


def parse_axioms(log, declaration):
    pattern = (
        r"^'" + re.escape(declaration)
        + r"'(?: does not depend on any axioms| depends on axioms: \[([^\]]*)\])\r?$"
    )
    matches = list(re.finditer(pattern, log, re.MULTILINE))
    require(len(matches) == 1, "missing or conflicting axiom report: " + declaration)
    axioms = sorted({
        name.strip() for name in (matches[0][1] or "").replace("\n", " ").split(",")
        if name.strip()
    })
    require(set(axioms) <= ALLOWED_AXIOMS, "forbidden axiom for " + declaration)
    return axioms


def execution_identity():
    return {
        "repository": REPOSITORY, "review_commit": os.environ.get("GITHUB_SHA"),
        "run_id": os.environ.get("GITHUB_RUN_ID"),
        "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
    }


def regular_bytes(path, root=None):
    root = OUT if root is None else root
    require(path.is_file() and not path.is_symlink(), "missing or non-regular file: " + str(path))
    require(path.resolve().is_relative_to(root.resolve()), "file escapes evidence root")
    return path.read_bytes()


def json_digest(value):
    return digest(json.dumps(value, sort_keys=True, separators=(",", ":")).encode())


def classify_modules(modules):
    stages = {}
    for module in modules:
        name = module["name"]
        imports = module.get("imports", [])
        require(isinstance(imports, list) and len(imports) == len(set(imports)),
                "missing or duplicated local import metadata")
        require(name not in stages and set(imports) <= stages.keys(),
                "duplicate module or non-topological import")
        stages[name] = ("geometry" if name in GEOMETRY_MODULES or
                        any(stages[dep] == "geometry" for dep in imports) else "foundations")
    return stages


def prepared_state():
    prepared = read_json("prepared.json")
    require(all(execution_identity().values()), "missing workflow execution identity")
    for key, expected in execution_identity().items():
        require(prepared.get(key) == expected, "prepared execution mismatch: " + key)
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY, "wrong repository")
    require(prepared.get("original_w08_commit") == W08_COMMIT, "prepared original pin mismatch")
    require(prepared.get("request_sha256") == digest(REQUEST.read_bytes()),
            "request changed after preparation")
    modules = prepared["modules"]
    require(isinstance(modules, list) and modules, "missing prepared modules")
    stages = classify_modules(modules)
    require(all(module.get("stage") == stages[module["name"]] for module in modules),
            "prepared stage classification mismatch")
    require(prepared.get("geometry_dependencies", False) or
            all(stage == "foundations" for stage in stages.values()),
            "geometry modules require dependency setup")
    require(not prepared.get("counting_dependencies", False) or
            prepared.get("geometry_dependencies", False), "counting setup requires geometry")
    return prepared


def context_binding(prepared):
    environment_record = read_json("environment.json")
    prepared_sha = digest(regular_bytes(OUT / "prepared.json"))
    require(environment_record.get("prepared_sha256") == prepared_sha,
            "compiler environment belongs to another prepared request")
    require(environment_record.get("formal_conjectures_commit") == FC_COMMIT and
            environment_record.get("mathlib_commit") == MATHLIB_COMMIT,
            "compiler environment pin mismatch")
    return {
        "prepared_sha256": prepared_sha,
        "environment_sha256": digest(regular_bytes(OUT / "environment.json")),
    }


def stage_modules(prepared, stage):
    return [module for module in prepared["modules"] if module["stage"] == stage]


def prepare():
    require(all(execution_identity().values()), "missing workflow execution identity")
    require(not any((OUT / name).exists() for name in
                    ("prepared.json", "checks.json", "foundations-checks.json",
                     "geometry-checks.json", "RESULT.json")),
            "refusing to overwrite an existing helper execution")
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY, "wrong repository")
    require(git_head(REVIEW) == os.environ["GITHUB_SHA"], "review commit mismatch")
    require(git_head(ORIGINAL) == W08_COMMIT, "original W08 commit mismatch")
    request_data = REQUEST.read_bytes()
    request = json.loads(request_data)
    require(request["schema_version"] == 1, "unsupported request schema")
    require(request["purpose"] == "research_helper_kernel_check", "wrong scope")
    geometry = request.get("geometry_dependencies", False)
    require(isinstance(geometry, bool), "geometry_dependencies must be Boolean")
    counting = request.get("counting_dependencies", False)
    require(isinstance(counting, bool), "counting_dependencies must be Boolean")
    require(not counting or geometry, "counting dependencies require geometry setup")
    conic_cap = (
        geometry and not counting
        and {module["name"] for module in request["modules"]}
            == set(CONIC_CAP_IMPORTS)
    )
    maximum = 13 if conic_cap else (12 if counting else (7 if geometry else 3))
    require(1 <= len(request["modules"]) <= maximum,
            "request exceeds its bounded local module count")
    (OUT / "sources").mkdir(parents=True, exist_ok=True)
    records = []
    seen = set()
    for module in request["modules"]:
        name = module["name"]
        require(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name), "invalid module name")
        require(name not in seen, "duplicate module")
        require(set(module.get("imports", [])) <= seen,
                "local imports must name earlier checked modules")
        seen.add(name)
        require(module["source_kind"] in {"review", "pinned_w08"}, "wrong source kind")
        root = REVIEW if module["source_kind"] == "review" else ORIGINAL
        source = source_bytes(root, module["path"], module["sha256"])
        data = source
        if module.get("guard_path"):
            guard = source_bytes(REVIEW, module["guard_path"], module["guard_sha256"])
            data += b"\n" + guard
        require(digest(data) == module["audit_sha256"], "assembled hash mismatch")
        text = data.decode("utf-8")
        require(not re.search(r"\b(?:sorry|admit|native_decide)\b", text),
                "forbidden proof token in reviewed module")
        require(not re.search(r"(?m)^\s*(?:axiom|unsafe|#eval)\b", text),
                "unapproved declaration or evaluation")
        declarations = module["declarations"]
        require(declarations and len(set(declarations)) == len(declarations),
                "missing or duplicated expected declarations")
        for declaration in declarations:
            require(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.]*", declaration),
                    "invalid declaration name")
            require("#print axioms _root_." + declaration in text,
                    "expected axiom command absent: " + declaration)
        output = OUT / "sources" / (name + ".lean")
        output.write_bytes(data)
        records.append(dict(module, audit_bytes=len(data), source_bytes=len(source)))
    stages = classify_modules(records)
    for record in records:
        record["stage"] = stages[record["name"]]
    require(geometry or all(stage == "foundations" for stage in stages.values()),
            "geometry modules require dependency setup")
    if geometry:
        if counting:
            required = GEOMETRY_CORE | GEOMETRY_EXTENSIONS | COUNTING_EXTENSIONS
            require(required <= seen <= required | COUNTING_OPTIONAL,
                    "unexpected aggregate counting dependency graph")
        elif conic_cap:
            require({module["name"]: module.get("imports", []) for module in records} ==
                    CONIC_CAP_IMPORTS, "unexpected conic-cap local import graph")
        elif CONIC_RADIUS_MODULES <= seen <= CONIC_RADIUS_MODULES | CONIC_RADIUS_OPTIONAL:
            expected_imports = {
                "W08HyperbolaSupport": [],
                "W08ConicRadius": ["W08HyperbolaSupport"],
            }
            if "W08ConicNormalization" in seen:
                expected_imports["W08ConicNormalization"] = ["W08HyperbolaSupport"]
            if "W08ConicTransfer" in seen:
                require("W08ConicNormalization" in seen,
                        "conic transfer requires the checked normalization")
                expected_imports["W08ConicTransfer"] = [
                    "W08ConicRadius", "W08ConicNormalization"]
            require({module["name"]: module.get("imports", []) for module in records} ==
                    expected_imports, "unexpected conic-radius local import graph")
        else:
            require(GEOMETRY_CORE <= seen <= GEOMETRY_CORE | GEOMETRY_EXTENSIONS,
                    "unexpected geometry dependency graph")
    else:
        require("W08GeometryBridge" not in seen, "geometry preparation is required")
    write_json("prepared.json", {
        **execution_identity(),
        "original_w08_commit": W08_COMMIT,
        "request_sha256": digest(request_data),
        "geometry_dependencies": geometry,
        "counting_dependencies": counting,
        "modules": records,
        "scope": "research helpers only",
    })
    if os.environ.get("GITHUB_OUTPUT"):
        with Path(os.environ["GITHUB_OUTPUT"]).open("a") as output:
            output.write("geometry=" + str(geometry).lower() + "\n")
    print("Prepared", len(records), "exact-byte helper modules.")


def environment():
    prepared_state()
    require(not (OUT / "environment.json").exists(), "compiler environment already recorded")
    require(git_head(FC) == FC_COMMIT, "formal-conjectures revision mismatch")
    require((FC / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1",
            "toolchain declaration mismatch")
    versions = {}
    for program in ("lean", "lake"):
        versions[program] = subprocess.check_output(
            [str(ELAN / "bin" / program), "--version"], cwd=FC, text=True
        ).strip()
    require("version 4.33.1," in versions["lean"], "unexpected Lean version")
    require("commit " + LEAN_COMMIT + "," in versions["lean"], "unexpected Lean commit")
    packages = []
    manifest = json.loads((FC / "lake-manifest.json").read_text())
    for package in manifest["packages"]:
        actual = git_head(FC / ".lake/packages" / package["name"])
        require(actual == package["rev"], "dependency revision mismatch: " + package["name"])
        packages.append({"name": package["name"], "commit": actual})
    require(any(p["name"] == "mathlib" and p["commit"] == MATHLIB_COMMIT
                for p in packages), "Mathlib pin mismatch")
    write_json("environment.json", {
        "prepared_sha256": digest(regular_bytes(OUT / "prepared.json")),
        "formal_conjectures_commit": FC_COMMIT,
        "mathlib_commit": MATHLIB_COMMIT,
        "versions": versions,
        "packages": packages,
        "lean_num_threads": os.environ.get("LEAN_NUM_THREADS"),
        "runner_runtime": "isolated hosted runner; no catalogue checker",
    })
    print(versions["lean"])


def geometry_state(prepared):
    if not prepared.get("geometry_dependencies"):
        require(not stage_modules(prepared, "geometry"), "unexpected geometry stage")
        return None
    geometry = read_json("geometry-environment.json")
    require(geometry.get("status") == "built" and
            geometry.get("probe_status") == "kernel_checked",
            "pinned geometry setup or axiom probe did not pass")
    for key, expected in execution_identity().items():
        require(geometry.get(key) == expected, "geometry execution mismatch: " + key)
    for key, expected in {
        "source_commit": W08_COMMIT, "formal_conjectures_commit": FC_COMMIT,
        "mathlib_commit": MATHLIB_COMMIT, "lean_commit": LEAN_COMMIT,
        "counting_dependencies": prepared.get("counting_dependencies", False),
    }.items():
        require(geometry.get(key) == expected, "geometry provenance mismatch: " + key)
    expected_sources = dict(GEOMETRY_BLOBS)
    if prepared.get("counting_dependencies"):
        expected_sources[BASE_REDUCTION + ".H3.R3"] = COUNTING_BLOB
    sources = geometry.get("sources", [])
    expected_modules = ["OMAReductions.R_" + identifier.replace(".", "_")
                        for identifier in expected_sources]
    require([source.get("module") for source in sources] == expected_modules,
            "missing, duplicate, or unexpected geometric dependency records")
    for source, (identifier, blob) in zip(sources, expected_sources.items()):
        name = "R_" + identifier.replace(".", "_")
        destination = FC / "OMAReductions" / (name + ".lean")
        compiled = FC / ".lake/build/lib/lean/OMAReductions" / (name + ".olean")
        require(source.get("source_commit") == W08_COMMIT and source.get("git_blob") == blob,
                "geometric source pin mismatch")
        require(source.get("destination") == str(destination) and
                source.get("olean_path") == str(compiled), "geometric dependency path mismatch")
        data = regular_bytes(destination, FC)
        actual_blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        require(actual_blob == blob and digest(data) == source.get("sha256"),
                "geometric source bytes changed")
        require(digest(regular_bytes(compiled, FC)) == source.get("olean_sha256"),
                "geometric compiled bytes changed")
    for action in ("build", "probe"):
        require(geometry.get(action, {}).get("exit_code") == 0 and
                geometry[action].get("timed_out") is False,
                "geometric compiler action failed: " + action)
        log = OUT / geometry[action]["log"]
        require(digest(regular_bytes(log)) == geometry[action].get("log_sha256"),
                "geometric compiler log changed")
    helpers = ["Erdos827Fan.complete_block", "Erdos827Fan.radius_coloring"]
    if prepared.get("counting_dependencies"):
        helpers += ["OMA.DenseMany.shadow_budget", "OMA.DenseMany.pair_ordered_le",
                    "OMA.DenseMany.vertex_bound", "OMA.DenseMany.ex_vertex_le"]
    probe_log = regular_bytes(OUT / geometry["probe"]["log"]).decode(errors="replace")
    require(geometry.get("helper_axioms") ==
            {declaration: parse_axioms(probe_log, declaration) for declaration in helpers},
            "geometric helper axiom records mismatch")
    require(digest(regular_bytes(OUT / "geometry/W08GeometryDependencyProbe.lean")) ==
            geometry.get("probe_source_sha256"), "geometric axiom probe source changed")
    return geometry


def validate_record_sequence(results, modules, binding):
    require(isinstance(results, list) and all(isinstance(record, dict) for record in results),
            "invalid helper result list")
    require([record.get("name") for record in results] == [module["name"] for module in modules],
            "missing, duplicate, stale, or reordered helper records")
    for record, module in zip(results, modules):
        for key, expected in {
            **binding, "stage": module["stage"], "audit_sha256": module["audit_sha256"],
            "source_sha256": module["sha256"],
        }.items():
            require(record.get(key) == expected, "helper record binding mismatch: " + key)


def validate_success(record, module, geometry_sha=None):
    name = module["name"]
    require(record.get("status") == "kernel_checked" and record.get("exit_code") == 0 and
            record.get("timed_out") is False and record.get("source_unchanged") is True,
            "helper did not pass: " + name)
    require(record.get("geometry_environment_sha256") == geometry_sha,
            "helper geometry evidence changed: " + name)
    source = OUT / "sources" / (name + ".lean")
    require(digest(regular_bytes(source)) == module["audit_sha256"],
            "checked helper source bytes changed: " + name)
    compiled_data = regular_bytes(source.with_suffix(".olean"))
    require(compiled_data and digest(compiled_data) == record.get("olean_sha256"),
            "checked helper compiled bytes changed: " + name)
    require(record.get("log") == name + ".log", "unexpected helper log")
    log = regular_bytes(OUT / record["log"])
    require(digest(log) == record.get("log_sha256"), "checked helper log changed: " + name)
    require(record.get("axioms") ==
            {decl: parse_axioms(log.decode(errors="replace"), decl)
             for decl in module["declarations"]}, "checked helper axiom records changed: " + name)


def write_stage(stage, modules, results, binding, geometry_sha=None):
    rows = [record for record in results if record["stage"] == stage]
    write_json(stage + "-checks.json", {
        **binding, "stage": stage, "modules": [module["name"] for module in modules],
        "records_sha256": json_digest(rows),
        "geometry_environment_sha256": geometry_sha,
        "status": ("kernel_checked" if all(row["status"] == "kernel_checked" for row in rows)
                   else "failed_or_incomplete"),
    })


def validate_stage(stage, modules, rows, binding, geometry_sha=None):
    manifest = read_json(stage + "-checks.json")
    for key, expected in {
        **binding, "stage": stage, "modules": [module["name"] for module in modules],
        "records_sha256": json_digest(rows), "geometry_environment_sha256": geometry_sha,
        "status": "kernel_checked",
    }.items():
        require(manifest.get(key) == expected, "incomplete or stale stage evidence: " + stage)


def compile_module(module, binding, geometry_sha=None):
    name = module["name"]
    source = OUT / "sources" / (name + ".lean")
    compiled = source.with_suffix(".olean")
    record = {
        **binding, "name": name, "stage": module["stage"],
        "audit_sha256": module["audit_sha256"], "source_sha256": module["sha256"],
        "geometry_environment_sha256": geometry_sha, "exit_code": None,
        "timeout_seconds": MODULE_TIMEOUT, "timed_out": False, "status": "failed",
        "log": name + ".log",
    }
    started = time.monotonic()
    fresh_output = not compiled.exists() and not compiled.is_symlink()
    try:
        require(digest(regular_bytes(source)) == module["audit_sha256"],
                "audit source changed before compilation")
        require(fresh_output, "refusing to reuse a preexisting compiled helper")
        launcher = (
            "import os,sys; "
            "old=os.environ.get('LEAN_PATH',''); "
            "os.environ['LEAN_PATH']=sys.argv[1]+(os.pathsep+old if old else ''); "
            "os.execvp('lean',['lean',*sys.argv[2:]])"
        )
        argv = [str(ELAN / "bin/lake"), "env", "python3", "-I", "-c", launcher,
                str(OUT / "sources"), "-R", str(OUT / "sources"),
                "-o", str(compiled), str(source)]
        record["command"] = argv
        compiler_env = os.environ.copy()
        compiler_env.pop("LEAN_PATH", None)
        compiler_env.pop("LEAN_SRC_PATH", None)
        with (OUT / record["log"]).open("w") as log:
            process = subprocess.Popen(
                argv, cwd=FC, env=compiler_env, stdin=subprocess.DEVNULL,
                stdout=log, stderr=subprocess.STDOUT, start_new_session=True,
            )
            try:
                record["exit_code"] = process.wait(timeout=MODULE_TIMEOUT)
            except subprocess.TimeoutExpired:
                try:
                    os.killpg(process.pid, signal.SIGTERM)
                except ProcessLookupError:
                    pass
                try:
                    process.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    pass
                try:
                    os.killpg(process.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                process.wait()
                record.update(exit_code=124, timed_out=True)
        log = regular_bytes(OUT / record["log"])
        record["log_sha256"] = digest(log)
        record["source_unchanged"] = digest(regular_bytes(source)) == module["audit_sha256"]
        require(record["exit_code"] == 0, "Lean process did not exit successfully")
        require(record["source_unchanged"], "audit source changed during compilation")
        record["axioms"] = {decl: parse_axioms(log.decode(errors="replace"), decl)
                            for decl in module["declarations"]}
        compiled_data = regular_bytes(compiled)
        require(compiled_data, "compiled helper output is empty")
        record["olean_sha256"] = digest(compiled_data)
        record["status"] = "kernel_checked"
    except Exception as error:
        record["reason"] = type(error).__name__ + ": " + str(error)
        # Failed outputs cannot accidentally be imported by a later independent check.
        if fresh_output and compiled.exists():
            compiled.unlink()
    record["elapsed_seconds"] = round(time.monotonic() - started, 3)
    return record


def run_stage(stage, prepared, results, binding, geometry_sha=None):
    modules = stage_modules(prepared, stage)
    for module in modules:
        dependencies = {record["name"]: record["status"] for record in results}
        if any(dependencies.get(dep) != "kernel_checked" for dep in module.get("imports", [])):
            record = {
                **binding, "name": module["name"], "stage": stage,
                "audit_sha256": module["audit_sha256"], "source_sha256": module["sha256"],
                "geometry_environment_sha256": geometry_sha,
                "status": "blocked_dependency", "exit_code": None,
                "reason": "a required local module did not pass its kernel/axiom check",
            }
        else:
            record = compile_module(module, binding, geometry_sha)
        results.append(record)
        write_json("checks.json", results)
        print(module["name"], record["status"], "exit", record["exit_code"], flush=True)
        if record["status"] == "failed" and (OUT / record["log"]).is_file():
            print((OUT / record["log"]).read_text(errors="replace")[-16000:], flush=True)
    # Empty stages also leave an explicit complete record set.
    write_json("checks.json", results)
    write_stage(stage, modules, results, binding, geometry_sha)
    rows = [record for record in results if record["stage"] == stage]
    require(len(rows) == len(modules) and all(row["status"] == "kernel_checked" for row in rows),
            stage + " helper checks failed")


def check_foundations():
    prepared = prepared_state()
    binding = context_binding(prepared)
    require(not any((OUT / name).exists() for name in
                    ("checks.json", "foundations-checks.json", "geometry-checks.json")),
            "foundation checks require fresh evidence")
    run_stage("foundations", prepared, [], binding)


def check_geometry():
    prepared = prepared_state()
    binding = context_binding(prepared)
    foundations = stage_modules(prepared, "foundations")
    results = read_json("checks.json")
    validate_record_sequence(results, foundations, binding)
    validate_stage("foundations", foundations, results, binding)
    for record, module in zip(results, foundations):
        validate_success(record, module)
    require(not (OUT / "geometry-checks.json").exists(), "geometry stage already recorded")
    geometry = geometry_state(prepared)
    geometry_sha = (digest(regular_bytes(OUT / "geometry-environment.json"))
                    if geometry is not None else None)
    run_stage("geometry", prepared, results, binding, geometry_sha)


def check():
    # Compatibility with the previous single check command. The caller still
    # prepares geometry first when it requests geometric modules.
    check_foundations()
    check_geometry()


def finalize():
    errors = []
    evidence = {}
    for name in ("prepared.json", "checks.json", "environment.json",
                 "geometry-environment.json", "foundations-checks.json", "geometry-checks.json"):
        try:
            evidence[name] = read_json(name) if (OUT / name).exists() else None
        except Exception as error:
            evidence[name] = None
            errors.append(name + ": " + str(error))
    prepared = evidence["prepared.json"] or {}
    checks = evidence["checks.json"] or []
    try:
        prepared = prepared_state()
        binding = context_binding(prepared)
        foundations = stage_modules(prepared, "foundations")
        geometric = stage_modules(prepared, "geometry")
        ordered = foundations + geometric
        validate_record_sequence(checks, ordered, binding)
        foundation_rows = checks[:len(foundations)]
        geometry_rows = checks[len(foundations):]
        validate_stage("foundations", foundations, foundation_rows, binding)
        geometry = geometry_state(prepared)
        geometry_sha = (digest(regular_bytes(OUT / "geometry-environment.json"))
                        if geometry is not None else None)
        validate_stage("geometry", geometric, geometry_rows, binding, geometry_sha)
        for record, module in zip(checks, ordered):
            validate_success(record, module, geometry_sha if module["stage"] == "geometry" else None)
    except Exception as error:
        errors.append(type(error).__name__ + ": " + str(error))
    faults = sorted(path.name for path in OUT.glob("fault-*.json"))
    ok = not errors and not faults
    write_json("RESULT.json", {
        "status": "kernel_checked" if ok else "failed_or_incomplete",
        **execution_identity(),
        "scope": "only the named conditional research helper statements",
        "official_checked": False, "catalog_obligation_closed": False,
        "new_submission": False, "independent_kernel_invocation": False,
        "prepared": prepared, "environment": evidence["environment.json"],
        "geometry_environment": evidence["geometry-environment.json"],
        "foundation_stage": evidence["foundations-checks.json"],
        "geometry_stage": evidence["geometry-checks.json"],
        "checks": checks, "faults": faults, "validation_errors": errors,
    })
    print("Overall:", "kernel_checked" if ok else "failed_or_incomplete")
    for error in errors:
        print(error, file=sys.stderr)


def main():
    mode = sys.argv[1]
    if mode == "gate":
        require(read_json("RESULT.json")["status"] == "kernel_checked",
                "helper result did not pass")
        return
    {"prepare": prepare, "environment": environment, "check": check,
     "check_foundations": check_foundations, "check_geometry": check_geometry,
     "finalize": finalize}[mode]()


if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        write_json("fault-" + (sys.argv[1] if len(sys.argv) > 1 else "args") + ".json",
                   {"error_type": type(error).__name__, "reason": str(error)})
        print(type(error).__name__ + ": " + str(error), file=sys.stderr)
        sys.exit(1)
