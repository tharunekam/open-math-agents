"""Check one immutable, clean proof commit with the unchanged official checker.

The support workflow and proof candidate are different authenticated checkouts.
Only the result directory is written by this wrapper; no source is copied into
the candidate checkout. Repository ownership/publication remains with the caller.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import stat
import subprocess
import time

REPOSITORY = "tharunekam/open-math-agents"
SUPPORT_REF = "refs/heads/research/continuation-proof-review-20261130"
TARGETS = {"oeis-a276825.R1.H1", "oeis-a387940.R1.H1"}
FC_COMMIT = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB_COMMIT = "0df444a360eaa60ab8c11dca51a86af692955474"
CHECKER_BLOB = "0863c4994bab16c572c45e96c10ce850144e9a47"
LINTER_BLOB = "914bb07844255fbc60d56444be5cb9542ddf0823"
SETUP_SHA256 = "d3d13049562831e9ce1cb8836c291a82e94c2266c33ba97c6439e519ff152b4d"
MANIFEST_PATH = "research/continuation-proof-review/clean/inputs.json"
RUNNER_PATH = "research/continuation-proof-review/run_clean_finite.py"
SETUP_PATH = "research/continuation-proof-review/setup_runtime.sh"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def insist(condition, reason):
    if not condition:
        raise ValueError(reason)


def fingerprint(path):
    insist(stat.S_ISREG(path.lstat().st_mode), "regular source file required: " + str(path))
    data = path.read_bytes()
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], timeout=30)


def git_text(repo, *args):
    return git(repo, *args).decode().strip()


def tracked_source(repo, relative, expected=None):
    path = repo / relative
    insist(path.resolve().is_relative_to(repo), "source escaped its checkout")
    actual = fingerprint(path)
    entries = git(repo, "ls-tree", "-z", "HEAD", "--", relative).split(b"\0")
    insist(len(entries) == 2 and entries[1] == b"", "one exact tracked entry required")
    metadata, name = entries[0].split(b"\t", 1)
    mode, kind, blob = metadata.decode().split()
    insist(name.decode() == relative and kind == "blob" and mode in {"100644", "100755"},
           "source must be a regular tracked blob")
    insist(blob == actual["git_blob"], "worktree differs from committed source: " + relative)
    if expected is not None:
        insist(actual == expected, "frozen source identity mismatch: " + relative)
    return {**actual, "mode": mode}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--runner-repo", type=Path, required=True)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--fc", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--id", required=True)
    args = parser.parse_args()
    runner, repo, fc, out = (p.resolve() for p in
                            (args.runner_repo, args.repo, args.fc, args.out))
    insist(repo != runner and not repo.is_relative_to(runner) and not runner.is_relative_to(repo),
           "separate support and candidate checkouts required")
    insist(not out.is_relative_to(repo) and not out.is_relative_to(runner),
           "result directory must be outside both checkouts")
    out.mkdir(parents=True, exist_ok=False)
    receipt = {"format": "clean-head-official-check-result-v1", "problem": args.id,
               "repository": REPOSITORY, "run_id": os.environ.get("GITHUB_RUN_ID"),
               "workflow_head": os.environ.get("GITHUB_SHA"), "checker_accepted": False,
               "normal_pr_acceptance": False, "parent_conjecture_proved": False,
               "target_claim_or_lease_created": False, "source_mutated": False}
    try:
        insist(args.id in TARGETS, "unknown finite target")
        insist(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY, "selected repository only")
        insist(os.environ.get("GITHUB_REF") == SUPPORT_REF, "reviewed support branch only")
        insist(git_text(runner, "rev-parse", "HEAD") == receipt["workflow_head"],
               "support checkout must match the workflow event")
        insist(Path(__file__).resolve() == runner / RUNNER_PATH, "execute the committed support wrapper")
        receipt["manifest"] = tracked_source(runner, MANIFEST_PATH)
        receipt["runner"] = tracked_source(runner, RUNNER_PATH)
        receipt["runtime_setup"] = tracked_source(runner, SETUP_PATH)
        insist(receipt["runtime_setup"]["sha256"] == SETUP_SHA256, "immutable runtime setup")
        manifest = json.loads((runner / MANIFEST_PATH).read_text())
        insist(manifest["format"] == "clean-head-finite-official-review-v1"
               and manifest["repository"] == REPOSITORY and set(manifest["proofs"]) == TARGETS,
               "exact clean-head manifest schema and targets")
        insist(manifest["formal_conjectures_commit"] == FC_COMMIT
               and manifest["mathlib_commit"] == MATHLIB_COMMIT
               and manifest["checker_blob"] == CHECKER_BLOB
               and manifest["linter_blob"] == LINTER_BLOB, "immutable verifier and dependency pins")
        expected = manifest["proofs"][args.id]
        for key in ("candidate_head", "base_head"):
            insist(isinstance(expected[key], str) and re.fullmatch(r"[0-9a-f]{40}", expected[key]),
                   "a real full Git commit is required for " + key)
        proof_path = "proofs/" + args.id + ".lean"
        insist(expected["file"] == proof_path, "exact canonical proof path")
        candidate_head = git_text(repo, "rev-parse", "HEAD")
        insist(candidate_head == expected["candidate_head"], "candidate checkout commit")
        parents = git_text(repo, "rev-list", "--parents", "-n", "1", "HEAD").split()
        insist(parents == [candidate_head, expected["base_head"]], "one exact candidate parent")
        changed = git(repo, "diff-tree", "--no-commit-id", "--name-status", "--no-renames",
                      "-r", "-z", expected["base_head"], candidate_head)
        insist(changed == b"A\0" + proof_path.encode() + b"\0",
               "candidate must add exactly its one canonical proof file")
        receipt.update(candidate_head=candidate_head, candidate_base=expected["base_head"],
                       candidate_parents=parents[1:], added_paths=[proof_path])
        receipt["proof"] = tracked_source(repo, proof_path, expected["proof"])
        insist(receipt["proof"]["mode"] == "100644", "regular non-executable proof file")
        source_inputs = {}
        for relative, blob in [("tools/check.sh", CHECKER_BLOB), ("tools/lint.py", LINTER_BLOB)]:
            source_inputs[relative] = tracked_source(repo, relative)
            insist(source_inputs[relative]["git_blob"] == blob, "unchanged " + relative)
        for kind in ("reduction", "statement"):
            relative = expected[kind + "_path"]
            source_inputs[relative] = tracked_source(repo, relative, expected[kind])
        source_inputs["data/catalog.json"] = tracked_source(repo, "data/catalog.json")
        catalog = json.loads((repo / "data/catalog.json").read_text())
        insist(catalog["meta"]["upstreamCommit"] == FC_COMMIT, "catalog runtime source pin")
        for project, pin in [(fc, FC_COMMIT), (fc / ".lake/packages/mathlib", MATHLIB_COMMIT)]:
            insist(git_text(project, "rev-parse", "HEAD") == pin, "dependency source pin")
        version = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=fc,
                                          text=True, timeout=60)
        insist("version 4.33.1," in version and
               "commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version, "compiler pin")
        (out / "lean-version.txt").write_text(version)
        (out / (args.id + ".lean")).write_bytes((repo / proof_path).read_bytes())
        (out / "inputs.json").write_bytes((runner / MANIFEST_PATH).read_bytes())
        receipt.update(source_inputs=source_inputs, inputs_verified=True,
                       checker_revision=candidate_head, proof_copied_into_candidate=False)
        command = ["bash", "tools/check.sh", proof_path, str(out / "verdict.json")]
        start = time.monotonic()
        with (out / "checker.log").open("w") as log:
            run = subprocess.run(command, cwd=repo, stdout=log, stderr=subprocess.STDOUT, timeout=3300)
        receipt.update(command=command, exit_code=run.returncode,
                       elapsed_seconds=round(time.monotonic() - start, 3),
                       checker_log=fingerprint(out / "checker.log"))
        insist(tracked_source(repo, proof_path, expected["proof"]) == receipt["proof"],
               "checker proof input remains exact")
        for relative, identity in source_inputs.items():
            insist(tracked_source(repo, relative) == identity, "checker source input changed: " + relative)
        insist(git_text(repo, "rev-parse", "HEAD") == candidate_head, "candidate HEAD remains exact")
        verdict = json.loads((out / "verdict.json").read_text())
        receipt["verdict"] = fingerprint(out / "verdict.json")
        receipt["actual_verdict"] = verdict
        insist(run.returncode == 0 and verdict.get("verdict") == "accepted", "official checker did not accept")
        insist(verdict.get("file") == proof_path and verdict.get("target") == expected["target"]
               and verdict.get("problem") == args.id and verdict.get("theorem") == "OMA.solution"
               and verdict.get("imports") == expected["import"] and verdict.get("errors") == [],
               "official verdict must name the exact target")
        text = verdict.get("log", "")
        reports = re.findall(r"'OMA\.solution' depends on axioms: \[([^]]*)\]", text)
        empty = re.findall(r"'OMA\.solution' does not depend on any axioms", text)
        insist(len(reports) + len(empty) == 1, "one complete actual named axiom report")
        axioms = {x.strip() for x in reports[0].split(",") if x.strip()} if reports else set()
        insist(axioms <= ALLOWED_AXIOMS and "sorryAx" not in text, "only allowed axioms")
        receipt.update(axioms=sorted(axioms), checker_accepted=True)
    except Exception as exc:
        receipt["error"] = str(exc)
        raise
    finally:
        (out / "result.json").write_text(json.dumps(receipt, indent=2) + "\n")
        print(json.dumps(receipt, indent=2), flush=True)


if __name__ == "__main__":
    main()
