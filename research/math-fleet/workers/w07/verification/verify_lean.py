#!/usr/bin/env python3
"""Verify this public helper bundle against an already-built pinned Lean runtime.

No installation, download, Lake invocation, Git mutation, environment dump, or
upload occurs. All new files go into a new caller-selected evidence directory.
The runtime is read under its existing shared runtime.lock. This is a helper
kernel/axiom check, not the project's official parent-theorem checker.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys

LEAN_VERSION = "4.33.1"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MATHLIB_COMMIT = "0df444a360eaa60ab8c11dca51a86af692955474"
NAMESPACE = "OMA.Research.A086811"
MODULES = ("ParityPairing", "PartitionAlgebra", "WeightedNormalization", "CyclotomicBridge", "DeclarationGuards",
           "FiniteInvolution", "OddWeightSlice", "OddPrimeSupply", "ExtensionGuards",
           "PrimeAvoidance", "PrimorialArithmetic", "TruncatedCyclotomicPair", "DivisorPairing",
           "CyclotomicNumerator", "SmallIndexTwo", "EvenIntegrality", "EvenGuards",
           "FinitePartitionExpansion", "PrimeSupportToggle", "EulerPartitionParity",
           "SmallIndexThree", "PartitionGuards",
           "SeriesPrefix", "NormalizedCyclotomicUnits", "SeriesEulerFactor",
           "CyclotomicPartitionBridge", "AllIndexIntegrality", "AllIndexGuards")
IMPORTS = {
    "ParityPairing": ["Mathlib"],
    "PartitionAlgebra": ["ParityPairing"],
    "WeightedNormalization": ["ParityPairing"],
    "CyclotomicBridge": ["WeightedNormalization"],
    "DeclarationGuards": ["PartitionAlgebra", "WeightedNormalization", "CyclotomicBridge"],
    "FiniteInvolution": ["PartitionAlgebra"],
    "OddWeightSlice": ["CyclotomicBridge"],
    "OddPrimeSupply": ["Mathlib"],
    "ExtensionGuards": ["DeclarationGuards", "FiniteInvolution", "OddWeightSlice", "OddPrimeSupply"],
    "PrimeAvoidance": ["OddPrimeSupply"],
    "PrimorialArithmetic": ["Mathlib"],
    "TruncatedCyclotomicPair": ["Mathlib"],
    "DivisorPairing": ["Mathlib"],
    "CyclotomicNumerator": ["ParityPairing", "TruncatedCyclotomicPair", "DivisorPairing"],
    "SmallIndexTwo": ["CyclotomicBridge", "TruncatedCyclotomicPair"],
    "EvenIntegrality": ["CyclotomicBridge", "CyclotomicNumerator", "PrimorialArithmetic", "SmallIndexTwo"],
    "EvenGuards": ["ExtensionGuards", "PrimeAvoidance", "PrimorialArithmetic", "TruncatedCyclotomicPair",
                   "DivisorPairing", "CyclotomicNumerator", "SmallIndexTwo", "EvenIntegrality"],
    "FinitePartitionExpansion": ["PartitionAlgebra"],
    "PrimeSupportToggle": ["FiniteInvolution", "OddWeightSlice", "PrimeAvoidance", "DivisorPairing"],
    "EulerPartitionParity": ["FinitePartitionExpansion", "PrimeSupportToggle"],
    "SmallIndexThree": ["CyclotomicBridge", "TruncatedCyclotomicPair", "PrimorialArithmetic"],
    "PartitionGuards": ["EvenGuards", "FinitePartitionExpansion", "PrimeSupportToggle",
                        "EulerPartitionParity", "SmallIndexThree"],
    "SeriesPrefix": ["TruncatedCyclotomicPair"],
    "NormalizedCyclotomicUnits": ["SeriesPrefix"],
    "SeriesEulerFactor": ["SeriesPrefix", "FinitePartitionExpansion"],
    "CyclotomicPartitionBridge": ["NormalizedCyclotomicUnits", "SeriesEulerFactor",
                                   "PrimeSupportToggle", "CyclotomicBridge"],
    "AllIndexIntegrality": ["CyclotomicPartitionBridge", "EulerPartitionParity",
                            "EvenIntegrality", "SmallIndexThree"],
    "AllIndexGuards": ["PartitionGuards", "AllIndexIntegrality"],
}
GUARD_MODULES = {"DeclarationGuards", "ExtensionGuards", "EvenGuards", "PartitionGuards", "AllIndexGuards"}
ABBREVIATIONS = {"FinitePartitionExpansion": {"MultiplicityVector"}}
NAMESPACE_BLOCKS = {module: ([] if module in GUARD_MODULES else [NAMESPACE]) for module in MODULES}
NAMESPACE_BLOCKS.update({
    "TruncatedCyclotomicPair": [NAMESPACE + ".Truncated", "CoeffEqThrough"],
    "DivisorPairing": [NAMESPACE + ".DivisorPairing"],
    "CyclotomicNumerator": [NAMESPACE + ".NumeratorParity"],
    "SeriesPrefix": [NAMESPACE, "SeriesCoeffEqThrough", "SeriesCoeffEqThrough"],
})
SECTION_BLOCKS = {module: [] for module in MODULES}
SECTION_BLOCKS.update({"CyclotomicBridge": [""], "OddWeightSlice": [""],
                       "TruncatedCyclotomicPair": ["Semiring", "CommSemiring", "Expansion", "Cyclotomic"],
                       "FinitePartitionExpansion": [""], "PrimeSupportToggle": [""],
                       "EulerPartitionParity": [""],
                       "SeriesPrefix": ["SeriesBridge"],
                       "NormalizedCyclotomicUnits": ["NormalizedUnits"],
                       "CyclotomicPartitionBridge": ["CyclotomicPartition"]})
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EXIT = {"invalid_bundle": 2, "runtime_not_ready": 10, "source_changed": 11,
        "compile_failed": 12, "axiom_rejected": 13, "audit_incomplete": 14,
        "io_failure": 70, "runtime_busy": 75, "timeout": 124, "interrupted": 130}


class VerificationError(Exception):
    def __init__(self, status: str, message: str):
        super().__init__(message)
        self.status, self.message = status, message


def fail(status: str, message: str) -> None:
    raise VerificationError(status, message)


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def inventory_code(source: str) -> str:
    """Remove nested comments and string contents while retaining line boundaries."""
    out, depth, quoted, index = [], 0, False, 0
    while index < len(source):
        pair, char = source[index:index + 2], source[index]
        if depth:
            if pair == "/-":
                depth += 1
                out.extend("  ")
                index += 2
                continue
            if pair == "-/":
                depth -= 1
                out.extend("  ")
                index += 2
                continue
            out.append("\n" if char == "\n" else " ")
        elif quoted:
            if char == "\\" and index + 1 < len(source):
                out.extend([" ", "\n" if source[index + 1] == "\n" else " "])
                index += 2
                continue
            if char == '"':
                quoted = False
            out.append("\n" if char == "\n" else " ")
        elif pair == "/-":
            depth = 1
            out.extend("  ")
            index += 2
            continue
        elif pair == "--":
            end = source.find("\n", index)
            end = len(source) if end < 0 else end
            out.extend(" " * (end - index))
            index = end
            continue
        elif char == '"':
            quoted = True
            out.append(" ")
        else:
            out.append(char)
        index += 1
    if depth or quoted:
        fail("invalid_bundle", "Unterminated comment or string in an allowlisted source.")
    return "".join(out)


def declaration_inventory(module: str, source: str) -> list[str]:
    """Track only the exact namespace/section forms used by the approved modules."""
    scopes, namespaces, sections, names = [], [], [], []
    identifier = r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*"
    for raw_line in inventory_code(source).splitlines():
        line = raw_line.strip()
        if re.match(r"^set_option\b", line):
            fail("invalid_bundle", "Option-prefixed commands are outside the inventory allowlist.")
        if line.startswith("@[") and line != "@[simp]":
            fail("invalid_bundle", "Only the approved standalone attribute form is supported.")
        match = re.fullmatch(r"namespace\s+(" + identifier + r")", line)
        if match:
            name = match.group(1)
            namespaces.append(name)
            scopes.append(("namespace", name))
            continue
        match = re.fullmatch(r"(?:noncomputable\s+)?section(?:\s+(" + identifier + r"))?", line)
        if match:
            name = match.group(1) or ""
            sections.append(name)
            scopes.append(("section", name))
            continue
        match = re.fullmatch(r"end(?:\s+(" + identifier + r"))?", line)
        if match:
            if not scopes:
                fail("invalid_bundle", "Unmatched namespace or section end.")
            _, name = scopes.pop()
            if match.group(1) is not None and match.group(1) != name:
                fail("invalid_bundle", "Named scope end does not match its opening.")
            continue
        match = re.match(r"^(theorem|def|abbrev)\s+([A-Za-z_][A-Za-z0-9_]*)\b", line)
        if match:
            kind, name = match.groups()
            if kind == "abbrev" and name not in ABBREVIATIONS.get(module, set()):
                fail("invalid_bundle", "An abbreviation is outside the exact module inventory allowlist.")
            prefix = ".".join(name for kind, name in scopes if kind == "namespace")
            if not prefix:
                fail("invalid_bundle", "Audited declarations must be inside their approved namespace.")
            names.append(prefix + "." + name)
            continue
        if re.match(r"^(?:namespace|section|noncomputable\s+section|end)\b", line):
            fail("invalid_bundle", "An unsupported namespace or section form is outside the inventory allowlist.")
        if re.match(r"^(?:(?:private|protected|noncomputable)\s+)*(?:theorem|def|lemma|abbrev|opaque|structure|class|inductive|instance|constant)\b", line):
            fail("invalid_bundle", "An unsupported declaration form is outside the inventory allowlist.")
    if scopes or namespaces != NAMESPACE_BLOCKS[module] or sections != SECTION_BLOCKS[module]:
        fail("invalid_bundle", "Namespace or section inventory differs from the exact module allowlist.")
    if module in GUARD_MODULES and names:
        fail("invalid_bundle", "Guard modules may not redefine audited declarations.")
    return names


def load_bundle(manifest_path: Path) -> tuple[dict, dict[str, bytes]]:
    """Validate only this allowlisted, flat public source bundle."""
    if manifest_path.name != "verification_manifest.json" or manifest_path.is_symlink():
        fail("invalid_bundle", "Manifest must be the regular verification_manifest.json file.")
    try:
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        fail("invalid_bundle", "Manifest cannot be read as JSON.")
    bundle = manifest_path.parent.resolve()
    if manifest.get("schema_version") != 1:
        fail("invalid_bundle", "Unsupported manifest schema.")
    pins = manifest.get("pins", {})
    if pins != {"lean_version": LEAN_VERSION, "lean_commit": LEAN_COMMIT,
                "mathlib_commit": MATHLIB_COMMIT}:
        fail("invalid_bundle", "Manifest pins do not match this runner.")
    entries = manifest.get("sources", [])
    if [e.get("module") for e in entries] != list(MODULES):
        fail("invalid_bundle", "Source modules or their compile order are outside the allowlist.")
    if manifest.get("allowed_axioms") != sorted(ALLOWED_AXIOMS):
        fail("invalid_bundle", "Axiom allowlist was changed.")
    runner = bundle / "verify_lean.py"
    if runner.resolve() != Path(__file__).resolve() or runner.is_symlink():
        fail("invalid_bundle", "Run the verifier contained in this bundle.")
    try:
        if digest(runner.read_bytes()) != manifest.get("runner_sha256"):
            fail("invalid_bundle", "Verifier source hash differs from its manifest.")
    except OSError:
        fail("invalid_bundle", "Verifier source cannot be read.")
    sources: dict[str, bytes] = {}
    targets: list[str] = []
    for entry in entries:
        module = entry["module"]
        filename = module + ".lean"
        if entry.get("file") != filename:
            fail("invalid_bundle", "Source path is outside the flat filename allowlist.")
        path = bundle / filename
        if path.is_symlink() or path.resolve().parent != bundle:
            fail("invalid_bundle", "Source symlinks or path escapes are not accepted.")
        try:
            data = path.read_bytes()
            source = data.decode("utf-8")
        except (OSError, UnicodeError):
            fail("invalid_bundle", "An allowlisted Lean source cannot be read.")
        if digest(data) != entry.get("sha256"):
            fail("source_changed", "A Lean source hash differs from its manifest.")
        if re.search(r"\b(?:sorry|admit|axiom|native_decide|unsafe)\b", source):
            fail("invalid_bundle", "A source contains a forbidden proof token.")
        imports = re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$", source, re.M)
        if imports != IMPORTS[module]:
            fail("invalid_bundle", "Source imports differ from the module allowlist.")
        names = declaration_inventory(module, source)
        if entry.get("targets") != names:
            fail("invalid_bundle", "Manifest targets do not enumerate this source's declarations.")
        targets.extend(names)
        sources[module] = data
    if len(targets) != len(set(targets)) or manifest.get("targets") != targets:
        fail("invalid_bundle", "Combined declaration targets are incomplete or duplicated.")
    return manifest, sources


def redact(text: str, known_paths: dict[str, Path]) -> str:
    for label, path in sorted(known_paths.items(), key=lambda item: -len(str(item[1]))):
        text = text.replace(str(path), "{" + label + "}")
    # Catch unexpected absolute paths without retaining their private contents.
    text = re.sub(r"(?<![A-Za-z0-9_])(?:[A-Za-z]:[\\/])[^\s\"'<>]+", "{absolute-path}", text)
    text = re.sub(r"(?<![A-Za-z0-9_}])/[^\s\"'<>]+", "{absolute-path}", text)
    return text


def run_process(command: list[str], *, cwd: Path, env: dict[str, str], timeout: int) -> tuple[int, str]:
    try:
        proc = subprocess.Popen(command, cwd=cwd, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, start_new_session=True)
    except OSError:
        fail("runtime_not_ready", "An explicitly required local executable could not start.")
    try:
        output, _ = proc.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        os.killpg(proc.pid, signal.SIGKILL)
        output, _ = proc.communicate()
        return EXIT["timeout"], output.decode("utf-8", errors="replace")
    except KeyboardInterrupt:
        os.killpg(proc.pid, signal.SIGKILL)
        output, _ = proc.communicate()
        return EXIT["interrupted"], output.decode("utf-8", errors="replace")
    return proc.returncode, output.decode("utf-8", errors="replace")


def git_read(path: Path, arguments: list[str], env: dict[str, str]) -> str:
    git = shutil.which("git", path=env["PATH"])
    if git is None:
        fail("runtime_not_ready", "Existing Git is required for read-only dependency pin checks.")
    command = [git, "--no-optional-locks", "-c", "core.fsmonitor=false", "-C", str(path)] + arguments
    code, output = run_process(command, cwd=path, env=env, timeout=30)
    if code in (EXIT["timeout"], EXIT["interrupted"]):
        fail("timeout" if code == EXIT["timeout"] else "interrupted", "Dependency pin inspection did not finish.")
    if code != 0:
        fail("runtime_not_ready", "A read-only dependency revision or cleanliness check failed.")
    return output.strip()


def validate_runtime(project: Path, runtime: Path, lean: Path, env: dict[str, str], report: dict) -> list[Path]:
    if not project.is_dir() or not runtime.is_dir() or not project.is_relative_to(runtime):
        fail("runtime_not_ready", "Project must already exist inside the supplied runtime root.")
    if not lean.is_file() or not os.access(lean, os.X_OK) or lean.name not in ("lean", "lean.exe"):
        fail("runtime_not_ready", "Supply an existing native Lean executable, not an installer or manager.")
    core = lean.parent.parent / "lib" / "lean"
    if not (core / "Init.olean").is_file():
        fail("runtime_not_ready", "Compiler must belong to an existing native toolchain with core imports; manager shims are not run.")
    try:
        magic = lean.read_bytes()[:4]
    except OSError:
        fail("runtime_not_ready", "Native Lean executable cannot be inspected.")
    if magic[:2] == b"#!":
        fail("runtime_not_ready", "Script wrappers are not accepted as the native compiler.")
    code, version = run_process([str(lean), "--version"], cwd=project, env=env, timeout=30)
    if code in (EXIT["timeout"], EXIT["interrupted"]):
        fail("timeout" if code == EXIT["timeout"] else "interrupted", "Native compiler identification did not finish.")
    if code != 0 or f"version {LEAN_VERSION}," not in version or f"commit {LEAN_COMMIT}," not in version:
        fail("runtime_not_ready", "Native compiler version or commit does not match the pinned runtime.")
    report["runtime"]["lean_version"] = LEAN_VERSION
    report["runtime"]["lean_commit"] = LEAN_COMMIT
    report["runtime"]["lean_binary_sha256"] = digest(lean.read_bytes())
    try:
        if (project / "lean-toolchain").read_text().strip() != "leanprover/lean4:v" + LEAN_VERSION:
            fail("runtime_not_ready", "Project lean-toolchain does not match the pinned compiler.")
        lake_manifest = json.loads((project / "lake-manifest.json").read_text())
        packages = lake_manifest["packages"]
    except (OSError, ValueError, KeyError, TypeError):
        fail("runtime_not_ready", "An existing resolved Lake manifest and toolchain file are required.")
    if not isinstance(packages, list):
        fail("runtime_not_ready", "Project dependency manifest has an invalid package list.")
    mathlib_entries = [p for p in packages if isinstance(p, dict) and p.get("name") == "mathlib"]
    if len(mathlib_entries) != 1 or mathlib_entries[0].get("rev") != MATHLIB_COMMIT:
        fail("runtime_not_ready", "Project Mathlib revision differs from the required pin.")
    mathlib = (project / ".lake" / "packages" / "mathlib").resolve()
    if not mathlib.is_relative_to(project) or not mathlib.is_dir():
        fail("runtime_not_ready", "Pinned Mathlib is absent or escapes the supplied project.")
    if git_read(mathlib, ["rev-parse", "HEAD"], env) != MATHLIB_COMMIT:
        fail("runtime_not_ready", "Mathlib checkout differs from the required pin.")
    git_read(mathlib, ["diff", "--no-ext-diff", "--no-textconv", "--quiet", "HEAD", "--"], env)
    try:
        trusted_manifest = json.loads((mathlib / "lake-manifest.json").read_text())
        expected = {}
        for package in trusted_manifest["packages"]:
            name, revision = package["name"], package["rev"]
            if (not isinstance(name, str) or not re.fullmatch(r"[A-Za-z0-9_-]+", name)
                    or name in expected or not re.fullmatch(r"[0-9a-f]{40}", revision)):
                fail("runtime_not_ready", "Pinned Mathlib dependency manifest has an unexpected package entry.")
            expected[name] = revision
    except (OSError, ValueError, KeyError, TypeError):
        fail("runtime_not_ready", "Pinned Mathlib's own dependency manifest is missing.")
    expected["mathlib"] = MATHLIB_COMMIT
    by_name = {}
    for package in packages:
        if not isinstance(package, dict) or package.get("name") not in expected:
            continue
        name = package["name"]
        if name in by_name or package.get("rev") != expected[name]:
            fail("runtime_not_ready", "Project dependency " + name + " does not match pinned Mathlib's exact graph.")
        by_name[name] = package["rev"]
    if by_name != expected:
        fail("runtime_not_ready", "Project does not contain pinned Mathlib's complete exact dependency graph.")
    imports = []
    evidence = {}
    import_status = {}
    for name, revision in sorted(by_name.items()):
        package = (project / ".lake" / "packages" / name).resolve()
        if not package.is_relative_to(project) or not package.is_dir():
            fail("runtime_not_ready", "Dependency " + name + " is absent or escapes the supplied project.")
        if name != "mathlib":
            if git_read(package, ["rev-parse", "HEAD"], env) != revision:
                fail("runtime_not_ready", "Dependency " + name + " is at the wrong revision.")
            git_read(package, ["diff", "--no-ext-diff", "--no-textconv", "--quiet", "HEAD", "--"], env)
        compiled = package / ".lake" / "build" / "lib" / "lean"
        if compiled.is_dir():
            imports.append(compiled)
            import_status[name] = "available"
        else:
            import_status[name] = "absent_directory_omitted"
        evidence[name] = revision
    mathlib_olean = mathlib / ".lake" / "build" / "lib" / "lean" / "Mathlib.olean"
    if not mathlib_olean.is_file() or not (core / "Init.olean").is_file():
        fail("runtime_not_ready", "Prebuilt Mathlib or core Lean imports are incomplete.")
    report["runtime"]["dependencies"] = evidence
    report["runtime"]["prebuilt_import_directories"] = import_status
    report["runtime"]["dependency_policy"] = "Only pinned Mathlib's exact dependency graph is inspected and imported; additional project dependencies are ignored."
    report["runtime"]["project_manifest_sha256"] = digest((project / "lake-manifest.json").read_bytes())
    report["runtime"]["mathlib_root_olean_sha256"] = digest(mathlib_olean.read_bytes())
    report["runtime"]["cache_scope"] = "Existing prebuilt imports reused; no cache rebuild or origin attestation performed."
    return imports + [core]


def check_environment(args: argparse.Namespace) -> int:
    """Pre-cache check with no evidence-directory creation and no proof execution."""
    if any(getattr(args, field) is None for field in ("project", "runtime", "lean")):
        fail("invalid_bundle", "Environment inspection requires project, runtime, and native lean paths.")
    project, runtime, lean = (getattr(args, k).resolve() for k in ("project", "runtime", "lean"))
    env = {"PATH": str(lean.parent) + os.pathsep + os.defpath,
           "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8", "LEAN_NUM_THREADS": "1", "GIT_CONFIG_NOSYSTEM": "1",
           "GIT_CONFIG_GLOBAL": os.devnull, "GIT_OPTIONAL_LOCKS": "0"}
    try:
        import fcntl
    except ImportError:
        fail("runtime_not_ready", "This runner requires POSIX shared flock support.")
    lock = runtime / "runtime.lock"
    if lock.is_symlink() or not lock.is_file():
        fail("runtime_not_ready", "The runtime owner must supply the existing regular runtime.lock file.")
    with lock.open("rb") as handle:
        try:
            fcntl.flock(handle.fileno(), fcntl.LOCK_SH | fcntl.LOCK_NB)
        except BlockingIOError:
            fail("runtime_busy", "The existing runtime has an exclusive owner; inspection was deferred.")
        report = {"runtime": {}}
        validate_runtime(project, runtime, lean, env, report)
    print(json.dumps({"status": "runtime_ready_no_proof_checked", "lean_proof_run": False,
                      "runtime": report["runtime"]}, sort_keys=True))
    return 0


def verify(args: argparse.Namespace, manifest: dict, sources: dict[str, bytes]) -> int:
    for field in ("project", "runtime", "lean", "output"):
        if getattr(args, field) is None:
            fail("invalid_bundle", "Execution requires project, runtime, lean, and output paths.")
    project, runtime, lean, output = (getattr(args, k).resolve() for k in ("project", "runtime", "lean", "output"))
    bundle = args.manifest.resolve().parent
    if output.exists() or output.is_relative_to(runtime) or output.is_relative_to(bundle):
        fail("invalid_bundle", "Evidence directory must be new and outside the runtime and source bundle.")
    try:
        output.mkdir(parents=False, exist_ok=False)
    except OSError:
        fail("io_failure", "The new evidence directory could not be created.")
    report = {"schema_version": 1, "started_utc": datetime.now(timezone.utc).isoformat(),
              "status": "not_checked", "scope": "A086811 research helpers only; parent theorem unresolved",
              "manifest_sha256": digest(args.manifest.read_bytes()), "runtime": {},
              "source_hashes": {m + ".lean": digest(data) for m, data in sources.items()},
              "checks": [], "axioms": {}, "official_checker_run": False,
              "network_requested": False, "uploads_performed": False}
    paths = {"runtime": runtime, "project": project, "toolchain": lean.parent.parent,
             "evidence": output, "bundle": bundle}
    env = {"PATH": str(lean.parent) + os.pathsep + os.defpath,
           "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8", "LEAN_NUM_THREADS": "1", "GIT_CONFIG_NOSYSTEM": "1",
           "GIT_CONFIG_GLOBAL": os.devnull, "GIT_OPTIONAL_LOCKS": "0"}
    lock_handle = None
    exit_code = 0
    try:
        try:
            import fcntl
        except ImportError:
            fail("runtime_not_ready", "This runner requires POSIX shared flock support.")
        lock = runtime / "runtime.lock"
        if lock.is_symlink() or not lock.is_file():
            fail("runtime_not_ready", "The runtime owner must supply the existing regular runtime.lock file.")
        lock_handle = lock.open("rb")
        try:
            fcntl.flock(lock_handle.fileno(), fcntl.LOCK_SH | fcntl.LOCK_NB)
        except BlockingIOError:
            fail("runtime_busy", "The existing runtime has an exclusive owner; no compilation was attempted.")
        imports = validate_runtime(project, runtime, lean, env, report)
        source_dir, build_dir, logs, tmp = (output / p for p in ("sources", "build", "logs", "tmp"))
        for path in (source_dir, build_dir, logs, tmp):
            path.mkdir()
        env["TMPDIR"] = str(tmp)
        env["LEAN_PATH"] = os.pathsep.join(str(p) for p in [build_dir] + imports)
        library_paths = [lean.parent.parent / "lib"] + [p.parent for p in imports if p.name == "lean"]
        env["LD_LIBRARY_PATH"] = os.pathsep.join(str(p) for p in library_paths)
        env["DYLD_LIBRARY_PATH"] = env["LD_LIBRARY_PATH"]
        for module, data in sources.items():
            (source_dir / (module + ".lean")).write_bytes(data)
        for module in MODULES:
            command = [str(lean), "--root=.", "-o", "../build/" + module + ".olean",
                       "-i", "../build/" + module + ".ilean", module + ".lean"]
            code, log = run_process(command, cwd=source_dir, env=env, timeout=args.timeout)
            (logs / (module + ".log")).write_text(redact(log, paths), encoding="utf-8")
            report["checks"].append({"module": module, "exit_code": code, "log": "logs/" + module + ".log"})
            if code in (EXIT["timeout"], EXIT["interrupted"]):
                fail("timeout" if code == EXIT["timeout"] else "interrupted", "Helper compilation did not finish; partial diagnostics are retained.")
            if code != 0 or re.search(r"(^|\n).*:\d+:\d+: error", log):
                fail("compile_failed", "An allowlisted helper or declaration guard did not compile; see its log.")
        audit = "import AllIndexGuards\n\n" + "\n".join(
            "#print axioms _root_." + target for target in manifest["targets"]) + "\n"
        (source_dir / "AxiomAudit.lean").write_text(audit, encoding="utf-8")
        report["generated_axiom_audit_sha256"] = digest(audit.encode())
        code, log = run_process([str(lean), "--root=.", "AxiomAudit.lean"],
                                cwd=source_dir, env=env, timeout=args.timeout)
        (logs / "AxiomAudit.log").write_text(redact(log, paths), encoding="utf-8")
        report["checks"].append({"module": "AxiomAudit", "exit_code": code, "log": "logs/AxiomAudit.log"})
        if code in (EXIT["timeout"], EXIT["interrupted"]):
            fail("timeout" if code == EXIT["timeout"] else "interrupted", "Axiom inspection did not finish; partial diagnostics are retained.")
        if code != 0 or re.search(r"(^|\n).*:\d+:\d+: error", log):
            fail("audit_incomplete", "The declaration axiom audit did not compile completely.")
        for target in manifest["targets"]:
            quoted = re.escape("'" + target + "'")
            empty = re.findall(quoted + r" does not depend on any axioms", log)
            reports = re.findall(quoted + r" depends on axioms: \[(.*?)\]", log, re.S)
            if len(empty) + len(reports) != 1:
                fail("audit_incomplete", "Every manifest target must have exactly one recognized axiom report.")
            axioms = set() if empty else {a.strip() for a in reports[0].replace("\n", " ").split(",") if a.strip()}
            report["axioms"][target] = sorted(axioms)
            if axioms - ALLOWED_AXIOMS:
                fail("axiom_rejected", "A declaration uses an axiom outside the fixed allowlist.")
        report["status"] = "kernel_checked_helpers"
    except VerificationError as error:
        report["status"], report["reason"] = error.status, error.message
        exit_code = EXIT[error.status]
    except Exception:
        report["status"], report["reason"] = "io_failure", "Local verification could not finish; no success verdict is recorded."
        exit_code = EXIT["io_failure"]
    except KeyboardInterrupt:
        report["status"], report["reason"] = "interrupted", "Local verification was interrupted."
        exit_code = EXIT["interrupted"]
    finally:
        if lock_handle is not None:
            lock_handle.close()
        report["exit_code"] = exit_code
        report["finished_utc"] = datetime.now(timezone.utc).isoformat()
        (output / "verification.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"status": report["status"], "exit_code": exit_code,
                      "evidence": "verification.json", "official_checker_run": False}))
    return exit_code


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest", type=Path, default=Path(__file__).with_name("verification_manifest.json"))
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--validate-only", action="store_true", help="Check only the public bundle; no runtime is needed.")
    mode.add_argument("--check-environment", action="store_true", help="Check existing compiler/dependency pins and imports only; no output directory is needed.")
    parser.add_argument("--project", type=Path)
    parser.add_argument("--runtime", type=Path)
    parser.add_argument("--lean", type=Path)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--timeout", type=int, default=300, help="Per-command limit in seconds, 1 through 1800.")
    args = parser.parse_args()
    if not 1 <= args.timeout <= 1800:
        parser.error("timeout must be between 1 and 1800 seconds")
    try:
        manifest, sources = load_bundle(args.manifest)
        if args.validate_only:
            print(json.dumps({"status": "bundle_validated", "lean_run": False,
                              "manifest_sha256": digest(args.manifest.read_bytes()),
                              "source_hashes": {m + ".lean": digest(data) for m, data in sources.items()},
                              "declaration_count": len(manifest["targets"])}))
            return 0
        if args.check_environment:
            return check_environment(args)
        return verify(args, manifest, sources)
    except VerificationError as error:
        print(json.dumps({"status": error.status, "exit_code": EXIT[error.status], "reason": error.message}))
        return EXIT[error.status]
    except Exception:
        print(json.dumps({"status": "io_failure", "exit_code": EXIT["io_failure"],
                          "reason": "Bundle or evidence I/O failed; no verification success is recorded."}))
        return EXIT["io_failure"]


if __name__ == "__main__":
    raise SystemExit(main())
