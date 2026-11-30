#!/usr/bin/env python3
"""Bounded complementary diagnostic, never an official Green14 proof verdict.

Inputs are immutable w04 artifacts. Both variants retain 215 explicit finite
evidence assumptions in the conditional endpoint; only subtree 82 is attempted.
No checker, queue, worker branch, catalog entry, or submitted proof is modified.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import time

BASE = "a6c662a4ab4827faf6bb90d9157ebcaf84792472"
BRANCH = "refs/heads/research/green14-cbv-review-20261130"
FC_PIN = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
LEAN_PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MATHLIB_PIN = "0df444a360eaa60ab8c11dca51a86af692955474"
TARGET = "OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1.H1"
PROOF = "proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.lean"
GEN = "research/math-fleet/workers/w04/diagnostics/"
NEW_PATHS = {".github/workflows/green14-cbv-review.yml", "research/green14-cbv-review/probe.py"}
INPUT_BLOBS = {
    "tools/check.sh": "0863c4994bab16c572c45e96c10ce850144e9a47",
    "tools/lint.py": "914bb07844255fbc60d56444be5cb9542ddf0823",
    PROOF: "ebea32ba950d155e4f74a3e5113e8d3d939b824e",
    "reductions/Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.lean": "3c13ae02855a990d0a05c3d0dac4b8d1aaae58c6",
    GEN + "abstract_checker.py": "279f313d7767dd25a48e7969924e6a0a8d713f34",
    GEN + "optimize_repaired.py": "a7dcd6a34a7f721ae298b28bd7d69d075c741c50",
    GEN + "make_optimized_diagnostics.py": "e33c0b022ea1f89ddbacb00f2985323e655a03ba",
}
HASHES = {
    "original": "a1c993a940d28b5bf7618d2ba599607e9d26a9bd2ff3e38eeb8965ca6b61ef89",
    "abstract": "b3e60a2b09b537e2814a3126c3f7bae5969143bff82ba812d213b88c25c4246b",
    "optimized": "0583f8a128976e31e04cd0ec87d10dd3a0501f055168cb190b0ed7afc75afee2",
    "control": "206c69422c02acc0a8aa26a98fed1a91a90a0febde4d34638690ac7a133e1093",
    "probe": "229b66c3166b56e5b767acf7245fe1a695badfc949843c4f01652243bf029402",
}
# Run 46361398450 rejected direct CBV at cut82 and found a recursion-depth
# limit only at blankMask in the setup prefix. These two follow-up candidates
# preserve the previously successful kernel evaluator for the actual cut.
VARIANTS = {
    "prefix-three": {
        "module": "Green14CbvPrefixThree", "replacements": 3,
        "body_sha256": "148f8fc0fc6b91ad11125316ded1fb7d48d6983dfd7ed8a9fb815ddbb8d816b8",
        "assembled_sha256": "cbfad987eba9e50f4cd7c2e22aa969f193f3fb9cb7fa4fd3ee02d72b92bf938a",
    },
    "prefix-four-depth": {
        "module": "Green14CbvPrefixFourDepth", "replacements": 4,
        "body_sha256": "636fb13a80bdac5617c76574be6020b20f80ee895f21da37c60b43cfd67097ae",
        "assembled_sha256": "70b85bae55755a5964c9e8963adbbc84dad13ffc1e11015c6112c7d79b33bd5f",
    },
}
GUARDS = '''
/-- The registered target is checked only under the explicit finite evidence input. -/
theorem OMA.Green14CbvReview.conditionalRegisteredTargetGuard
    (evidence : _root_.OMA.W315Gap112.CutEvidence) :
    _root_.OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1.H1 :=
  _root_.OMA.green15_diagnostic evidence

namespace OMA.W315Gap112
/-- This guard binds the one independently checked finite subtree. -/
theorem finiteSubtree82Guard : Closed cutState82 := timedSubtree82
end OMA.W315Gap112

#print axioms OMA.Green14CbvReview.conditionalRegisteredTargetGuard
#print axioms OMA.W315Gap112.finiteSubtree82Guard
'''
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"'([^'\r\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def call(args, cwd):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def git(repo, *args):
    return call(["git", *args], repo)


def exact(path, expected):
    require(path.is_file() and not path.is_symlink(), "not a regular input: " + str(path))
    data = path.read_bytes()
    require(sha(data) == expected, "SHA256 mismatch: " + str(path))
    return data


def write_json(path, data):
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")


def provenance(repo):
    require(os.environ.get("GITHUB_REF") == BRANCH, "wrong diagnostic branch")
    require(git(repo, "merge-base", BASE, "HEAD") == BASE, "base is not an ancestor")
    changes = git(repo, "diff", "--name-status", "--no-renames", BASE, "HEAD").splitlines()
    seen = set()
    for change in changes:
        status, path = change.split("\t", 1)
        require(status == "A" and (path in NEW_PATHS or path.startswith("research/green14-cbv-review/reviews/")),
                "unexpected modification since immutable base: " + change)
        seen.add(path)
    require(NEW_PATHS <= seen, "expected both new diagnostic paths")
    require(not git(repo, "diff", "--name-only"), "tracked working tree is dirty")
    inputs = {}
    for path, blob in INPUT_BLOBS.items():
        require(git(repo, "rev-parse", BASE + ":" + path) == blob, "base blob mismatch: " + path)
        require(git(repo, "rev-parse", "HEAD:" + path) == blob, "head blob mismatch: " + path)
        data = subprocess.check_output(["git", "show", BASE + ":" + path], cwd=repo)
        inputs[path] = {"git_blob": blob, "sha256": sha(data), "bytes": len(data)}
        if path != PROOF:
            require((repo / path).is_file() and not (repo / path).is_symlink(), "missing regular input: " + path)
            require((repo / path).read_bytes() == data, "worktree input differs: " + path)
    require(json.loads((repo / "data/catalog.json").read_text())["meta"]["upstreamCommit"] == FC_PIN,
            "catalog runtime pin changed")
    return {"base_commit": BASE, "head_commit": git(repo, "rev-parse", "HEAD"),
            "head_tree": git(repo, "rev-parse", "HEAD^{tree}"), "branch": BRANCH, "inputs": inputs,
            "changes_from_base": changes,
            "dependency_trees": {p: git(repo, "rev-parse", BASE + ":" + p) for p in ("reductions", "statements", "data")}}


def runtime(fc):
    require(git(fc, "rev-parse", "HEAD") == FC_PIN, "formal-conjectures pin mismatch")
    mathlib = fc / ".lake/packages/mathlib"
    require(git(mathlib, "rev-parse", "HEAD") == MATHLIB_PIN, "Mathlib pin mismatch")
    require(not git(mathlib, "diff", "--name-only"), "Mathlib tracked sources changed")
    version = call(["lake", "env", "lean", "--version"], fc)
    require("version 4.33.1," in version and LEAN_PIN[:12] in version, "Lean version/commit mismatch: " + version)
    return {"formal_conjectures_commit": FC_PIN, "mathlib_commit": MATHLIB_PIN, "lean_commit": LEAN_PIN,
            "lean_version": version, "lean_toolchain": (fc / "lean-toolchain").read_text().strip()}


def assemble(probe, variant):
    require(sha(probe) == HASHES["probe"], "optimized probe bytes mismatch")
    source = probe.decode()
    require(source.count("decide +kernel") == 5, "expected exactly five original evaluator sites")
    needle = "check_sound 218 cutState82 3309 (by decide +kernel)"
    require(source.count(needle) == 1, "finite subtree82 proof changed")
    require(variant in VARIANTS, "unknown variant")
    body = source
    for site in [
        "  revert d t\n  decide +kernel\n",
        "forceClosed cutState91 9 13 191 (by decide +kernel)",
        "forceClosed cutState300 32 6 98 (by decide +kernel)",
    ]:
        require(body.count(site) == 1, "setup evaluator site changed")
        body = body.replace(site, site.replace("decide +kernel", "decide_cbv"))
    if variant == "prefix-four-depth":
        blank = "          blankMask.testBit (stride*t.val) = true := by decide +kernel\n"
        require(body.count(blank) == 1, "blankMask evaluator site changed")
        body = body.replace(blank,
            "          blankMask.testBit (stride*t.val) = true := by\n"
            "        set_option maxRecDepth 30000 in\n"
            "          decide_cbv\n")
    require(needle in body, "the successful kernel cut evaluator must remain unchanged")
    spec = VARIANTS[variant]
    require(body.count("decide_cbv") == spec["replacements"], "unexpected CBV site count")
    require(sha(body.encode()) == spec["body_sha256"], "variant body mismatch")
    assembled = (body + GUARDS).encode()
    require(sha(assembled) == spec["assembled_sha256"], "assembled guard/source mismatch")
    return assembled


def prepare(repo, fc, out):
    provenance_data = provenance(repo)
    runtime_data = runtime(fc)
    out.mkdir(parents=True, exist_ok=True)
    work = fc / "cbv-generation"
    work.mkdir(exist_ok=True)
    original = subprocess.check_output(["git", "show", BASE + ":" + PROOF], cwd=repo)
    require(sha(original) == HASHES["original"], "original proof SHA256 mismatch")
    (work / "Original.lean").write_bytes(original)
    stages = [
        ("abstract_checker.py", [work / "Original.lean", work / "Abstract.lean"]),
        ("optimize_repaired.py", [work / "Abstract.lean", work / "Optimized.lean", work / "optimized-manifest.json"]),
        ("make_optimized_diagnostics.py", [work / "Optimized.lean", work]),
    ]
    for script, args in stages:
        subprocess.run([sys.executable, "-I", str(repo / GEN / script), *map(str, args)], check=True, cwd=repo)
    for name, path in {"abstract": "Abstract.lean", "optimized": "Optimized.lean", "control": "Green15ControlDiagnostic.lean", "probe": "Green15TimedSubtree.lean"}.items():
        exact(work / path, HASHES[name])
    probe = (work / "Green15TimedSubtree.lean").read_bytes()
    for variant, spec in VARIANTS.items():
        source = assemble(probe, variant)
        (fc / (spec["module"] + ".lean")).write_bytes(source)
        (out / (spec["module"] + ".lean")).write_bytes(source)
    for folder, lib, prefix in [("reductions", "OMAReductions", "R_"), ("statements", "OMAStatements", "S_")]:
        (fc / lib).mkdir(exist_ok=True)
        for source in sorted((repo / folder).glob("*.lean")):
            require(not source.is_symlink(), "symlink dependency")
            module = prefix + re.sub(r"[^A-Za-z0-9]", "_", source.stem) + ".lean"
            shutil.copyfile(source, fc / lib / module)
        lake = fc / "lakefile.toml"
        if 'name = "' + lib + '"' not in lake.read_text():
            with lake.open("a") as handle:
                handle.write('\n[[lean_lib]]\nname = "' + lib + '"\nglobs = ["' + lib + '.+"]\n')
    write_json(out / "provenance.json", {
        **provenance_data, "runtime": runtime_data, "intermediate_sha256": HASHES, "variants": VARIANTS,
        "target": TARGET, "scope": "conditional endpoint plus one finite subtree; 215 finite evidence inputs remain",
        "official_checker_run": False, "complete_target_proved": False,
    })


def audit(log, returncode, module):
    errors = []
    if returncode != 0:
        errors.append("compiler process exit was " + str(returncode))
    if "sorryAx" in log or re.search(r"(^|\n).*\berror:", log):
        errors.append("compiler error or sorryAx present")
    matches = list(REPORT.finditer(log))
    starts = re.findall(r"'[^'\r\n]+' (?:depends on axioms:|does not depend on any axioms)", log)
    if len(matches) != 4 or len(starts) != 4:
        errors.append("expected exactly four complete axiom reports")
    reports = {}
    for match in matches:
        name, body = match.groups()
        axioms = [] if body is None else [a.strip() for a in body.split(",") if a.strip()]
        if name in reports:
            errors.append("duplicate axiom report: " + name)
        reports[name] = axioms
        if not set(axioms) <= ALLOWED_AXIOMS:
            errors.append("unapproved axioms for " + name + ": " + repr(axioms))
    public = {"OMA.green15_diagnostic", "OMA.Green14CbvReview.conditionalRegisteredTargetGuard", "OMA.W315Gap112.finiteSubtree82Guard"}
    private = [name for name in reports if re.fullmatch(r"_private\." + re.escape(module) + r"\.\d+\.OMA\.W315Gap112\.timedSubtree82", name)]
    if len(private) != 1 or set(reports) != public | set(private):
        errors.append("axiom report names do not match both proofs and both guards")
    return {"passed": not errors, "errors": errors, "axiom_reports": reports, "compiler_returncode": returncode,
            "complete_target_proved": False, "official_checker_run": False}


def run_probes(fc, out):
    runtime_data = runtime(fc)
    outcomes = {}
    for variant, spec in VARIANTS.items():
        source_path = fc / (spec["module"] + ".lean")
        exact(source_path, spec["assembled_sha256"])
        exact(out / source_path.name, spec["assembled_sha256"])
        log_path, resources_path = out / (variant + ".log"), out / (variant + "-resources.log")
        command = ["/usr/bin/time", "-v", "-o", str(resources_path), "timeout", "--signal=TERM", "--kill-after=10s", "300s",
                   "lake", "env", "lean", "-j1", "-DElab.async=false", "-M10000", source_path.name]
        started = time.monotonic()
        with log_path.open("wb") as log:
            process = subprocess.Popen(command, cwd=fc, stdout=log, stderr=subprocess.STDOUT,
                                       start_new_session=True)
            try:
                code = process.wait(timeout=330)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                process.wait()
                code = 124
        data = log_path.read_bytes()
        result = audit(data.decode(errors="replace"), code, spec["module"])
        result.update({"variant": variant, "source_sha256": sha(source_path.read_bytes()), "log_sha256": sha(data),
                       "resources_sha256": sha(resources_path.read_bytes()) if resources_path.exists() else None,
                       "wall_seconds": round(time.monotonic() - started, 3), "command": command,
                       "limits": {"timeout_seconds": 300, "kill_grace_seconds": 10, "lean_memory_option_mb": 10000,
                                  "address_space_limit": "not imposed: Lean thread reservations are not resident memory"},
                       "runtime": runtime_data})
        write_json(out / (variant + "-result.json"), result)
        outcomes[variant] = result
        print(json.dumps({"variant": variant, "passed": result["passed"], "errors": result["errors"]}), flush=True)
    write_json(out / "summary.json", {"variants": outcomes, "complete_target_proved": False, "official_checker_run": False,
                                      "scope": "two evaluator diagnostics for one of 215 finite subtree obligations"})
    return 0 if all(r["passed"] for r in outcomes.values()) else 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=["prepare", "run"])
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    parser.add_argument("--fc", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    repo, fc, out = args.repo.resolve(), args.fc.resolve(), args.out.resolve()
    require(fc == Path("/mnt/oma/fc") and out == fc / "cbv-review-output", "unexpected output location")
    if args.command == "prepare":
        prepare(repo, fc, out)
        return 0
    return run_probes(fc, out)


if __name__ == "__main__":
    sys.exit(main())
