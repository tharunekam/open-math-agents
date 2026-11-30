"""Independently audit the actual Erdos386 forall hosted-verifier artifact.

This script reads downloaded evidence only. It invokes no Lean, GitHub mutation,
or project verifier; all comparisons below are implemented separately.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import sys
import zipfile

ROOT = Path(__file__).resolve().parent
REPO = "tharunekam/open-math-agents"
RUN = 46369437107
JOB = 141682602802
HEAD = "6241d16736a11fba205175f4c8fc59e253c7c576"
TARGET = "Erdos386.erdos_386.variants.forall.R1.H1"
PROOF_PATH = f"proofs/{TARGET}.lean"
PROOF_SHA = "d7f0fb23af15cf3c80dc03de661054856a62d6e9caeac1b96514f9e1b8f894b2"
PROOF_BLOB = "3af10fba1e5bc582b3bc421d902358224bb099f2"
VERIFIER_COMMIT = "e7ef1b98250fda5d75b8dfbcb111e063e2d31bf8"
PINS = {
    "checker_repository": REPO,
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
VERIFIER_HASHES = {
    ".github/workflows/math-fleet-verify.yml": "4c907dc10c6c7e483b0b95a7ddee02aa364d735c8e47ce41f3bff90956dfec67",
    "research/math-fleet/verifier/verify.py": "dc5fc0993d8c14ca58102f4202ea66a728d58436cc58730fa5a1b44be3d5772c",
    "research/math-fleet/verifier/lake-log.py": "5f57b54f98fddf9fa4134c471725fe25e171b8826d1c49c30646940f96d0b8ac",
}
ALLOW_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
checks = []


def digest(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def check(condition, label):
    if not condition:
        raise ValueError(label)
    checks.append(label)


def unique(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("duplicate JSON key: " + key)
        result[key] = value
    return result


def parse(raw):
    return json.loads(raw, object_pairs_hook=unique)


def main():
    metadata = parse((ROOT / "artifact-metadata.json").read_bytes())
    run = parse((ROOT / "run-metadata.json").read_bytes())
    raw = (ROOT / "artifact.zip").read_bytes()
    check(run["id"] == RUN and run["head_sha"] == HEAD, "actual run/head identity")
    check(run["status"] == "completed" and run["conclusion"] == "success", "actual run completed successfully")
    check(run["event"] == "push" and run["head_branch"] == "research/math-fleet/w01" and
          run["path"] == ".github/workflows/math-fleet-w01-erdos386-forall-verify.yml" and run["run_attempt"] == 1,
          "exact owner push workflow, branch, and first run attempt")
    job = parse((ROOT / "job-metadata.json").read_bytes())
    check(job["id"] == JOB and job["status"] == "completed" and job["conclusion"] == "success",
          "exact actual job completed successfully")
    steps = {s["name"]: s for s in job["steps"]}
    for step in ("Verify source hashes, toolchain pins and official lint",
                 "Record actual compiler versions and check every dependency revision",
                 "Run unmodified official checker and capture complete evidence",
                 "Bind actual guard, full axiom report and exit code",
                 "Upload actual verification evidence", "Require acceptance for the pushed proof"):
        check(steps[step]["status"] == "completed" and steps[step]["conclusion"] == "success",
              "required actual workflow step succeeded: " + step)
    check(metadata["workflow_run"]["id"] == RUN and metadata["workflow_run"]["head_sha"] == HEAD,
          "artifact belongs to exact run/head")
    check(metadata["name"] == f"math-fleet-w01-erdos386-forall-{HEAD}-{run['run_attempt']}", "exact artifact name/attempt")
    check(metadata["digest"] == "sha256:" + digest(raw), "downloaded archive digest equals GitHub digest")
    check(len(raw) == metadata["size_in_bytes"], "downloaded archive byte length")
    with zipfile.ZipFile(ROOT / "artifact.zip") as archive:
        entries = [i for i in archive.infolist() if not i.is_dir()]
        check(len(entries) == len({i.filename for i in entries}), "no duplicate archive filenames")
        for entry in entries:
            path = PurePosixPath(entry.filename)
            check(not path.is_absolute() and ".." not in path.parts and "\\" not in entry.filename,
                  "safe archive path: " + entry.filename)
        files = {entry.filename: archive.read(entry) for entry in entries}
    lines = files["SHA256SUMS"].decode().splitlines()
    expected_files = {}
    for line in lines:
        match = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        check(match is not None, "valid checksum entry")
        sha, name = match.groups()
        check(name not in expected_files, "unique checksum path: " + name)
        expected_files[name] = sha
    check(set(expected_files) == set(files) - {"SHA256SUMS"}, "checksum manifest covers every artifact file")
    for name, sha in expected_files.items():
        check(digest(files[name]) == sha, "checksum matches: " + name)
    output = ROOT / "evidence"
    output.mkdir(exist_ok=True)
    for name, data in files.items():
        dst = output / name
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes(data)

    js = lambda name: parse(files[name])
    request = js("request.json")
    expected_request = dict(PINS, schema_version=1, purpose="proof_verification",
                            request_id="w01-erdos386-forall-" + HEAD, target_id=TARGET,
                            source_repository=REPO, source_commit=HEAD, proof_path=PROOF_PATH,
                            proof_git_blob=PROOF_BLOB, proof_sha256=PROOF_SHA)
    check(request == expected_request, "exact immutable request schema, inputs and pins")
    key_fields = {k: request[k] for k in (*PINS, "proof_path", "proof_sha256")}
    key = digest(json.dumps(key_fields, sort_keys=True, separators=(",", ":")).encode())
    source = files["source.lean"]
    check(source == (ROOT / "published-source.lean").read_bytes(), "artifact source equals independently fetched published source")
    check(digest(source) == PROOF_SHA and blob(source) == PROOF_BLOB, "source SHA256 and Git blob")
    check(blob((ROOT / "pinned-reduction.lean").read_bytes()) == "f2d927ee05b287659bb3b02ce45a606f44dba3e2",
          "independently fetched exact registered reduction bytes")
    check(blob((ROOT / "published-driver.py").read_bytes()) == "4f12e37dbc5a83b1a4793abaa25b438b68435dd1" and
          digest((ROOT / "published-driver.py").read_bytes()) == "77fccaab0360f17a31f19daee1d33bbd5c98b7e20fc6c04283c837aac7d81565",
          "published driver equals previously independently reviewed adapter bytes")
    check(blob((ROOT / "published-workflow.yml").read_bytes()) == "b821a97b4120a08134e366aa9fc22f6b422bb931" and
          digest((ROOT / "published-workflow.yml").read_bytes()) == "6015f689f6d76195021c237646d4bd6b3d4edda3cb34e55fe3f226af32e7d645",
          "published workflow equals previously independently reviewed adapter bytes")
    validation = js("validation.json")
    check(validation["status"] == "validated", "this run executed verification rather than skipping documentation")
    check(validation["verification_key"] == key, "validation verification key")
    check(validation["request_sha256"] == digest(files["request.json"]), "exact request byte digest")
    check(validation["parent_reduction_git_blob"] == "f2d927ee05b287659bb3b02ce45a606f44dba3e2",
          "exact registered reduction identity")
    check(validation["upstream_verifier_commit_in_owner_repository"] == VERIFIER_COMMIT, "frozen verifier commit")
    check(validation["owner_driver_sha256"] == digest((ROOT / "published-driver.py").read_bytes()), "exact published driver bytes")
    check(validation["owner_workflow_sha256"] == digest((ROOT / "published-workflow.yml").read_bytes()), "exact published workflow bytes")
    provenance = js("provenance.json")
    check(provenance["request"] == request and provenance["verification_key"] == key, "provenance request/key binding")
    check(provenance["workflow_commit"] == HEAD and str(provenance["run_id"]) == str(RUN) and
          str(provenance["run_attempt"]) == str(run["run_attempt"]), "provenance exact run/head/attempt")
    check(provenance["checker_sha256"] == CHECKER_HASHES, "exact official checker/lint/audit identities")
    check(provenance["verifier_files_sha256"] == VERIFIER_HASHES, "exact frozen verifier/log-wrapper/workflow identities")
    check(provenance["catalog_sha256"] == "ecb4877fc0a9c2e52f39d7cc76260a4a6370ce9fb2335839422d1422086a357f",
          "catalog bytes independently matched to pinned checker Git blob")
    pinned_manifest = (ROOT / "pinned-fc-lake-manifest.json").read_bytes()
    check(blob(pinned_manifest) == "fae5d498d3f9dc3f6d1efd7c2adc03dd5bb6c8d6" and
          digest(pinned_manifest) == "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9",
          "independently pinned public compiler-library manifest identities")
    check(provenance["fc_manifest_sha256"] == digest(pinned_manifest), "independently fetched pinned FC manifest")
    environment = js("environment.json")
    expected_packages = {p["name"]: p["rev"] for p in parse(pinned_manifest)["packages"]}
    check(environment["packages"] == expected_packages, "all nine dependency revisions independently match pinned manifest")
    check(re.search(r"\bversion 4\.33\.1(?:[, )])", environment["versions"]["lean"]) is not None,
          "actual Lean compiler version 4.33.1")
    check(environment["elan_bootstrap_commit"] == "3cc76985a1becb3c03cd65c1c5007e6f186ae474", "pinned Elan bootstrap source")
    if "elan-init.sh" in files:
        check(digest(files["elan-init.sh"]) == "a620ff1641616222c8d37c54845492004bb84d6877cdbc944dd65c1aa685bf53",
              "downloaded bootstrap script checksum")
    check(js("lint-exit.json")["exit_code"] == 0, "official lint exit zero")
    lint, verdict, result = js("lint.json"), js("verdict.json"), js("result.json")
    expected_fields = {"file": PROOF_PATH, "type": "step", "problem": TARGET, "ok": True,
                       "polarity": "proof", "theorem": "OMA.solution",
                       "target": "OMA.R_Erdos386_erdos_386_variants_forall_R1.H1", "imports": "OMAReductions.R_Erdos386_erdos_386_variants_forall_R1"}
    check(all(lint.get(k) == v for k, v in expected_fields.items()), "lint binds exact theorem/target/path/import")
    check(not lint.get("errors") and not lint.get("skipAxiomsOf"), "no lint errors or skipped axiom targets")
    check(verdict["verdict"] == "accepted", "actual official verdict accepted")
    check(all(verdict.get(k) == v for k, v in lint.items()), "official verdict metadata equals preflight lint")
    checker_exit = js("checker-exit.json")
    check(checker_exit["exit_code"] == 0, "actual official checker exit zero")
    check(checker_exit["argv"][:3] == ["bash", "tools/check.sh", PROOF_PATH] and len(checker_exit["argv"]) == 4,
          "unchanged official checker invocation")
    build, proof = js("build-invocation.json"), js("proof-invocation.json")
    check(build["exit_code"] == 0 and proof["exit_code"] == 0, "actual import build and proof exits zero")
    check(build["argv"][1:] == ["build", expected_fields["imports"]], "exact import build arguments")
    check(len(proof["argv"]) == 4 and proof["argv"][1:3] == ["env", "lean"], "exact Lean proof arguments without injected flags")
    guard = "example : _root_.OMA.R_Erdos386_erdos_386_variants_forall_R1.H1 := _root_.OMA.solution"
    suffix = ("\n" + guard + "\n#print axioms OMA.solution\n").encode()
    check(files["compiled-submission.lean"] == source + suffix, "actual compiled bytes equal exact source plus root-qualified guard and axiom audit")
    check(files["guard.lean"] == (guard + "\n").encode(), "saved root-qualified guard matches exact target")
    check(proof["compiled_sha256"] == digest(source + suffix), "actual proof invocation compiled-source digest")
    log = files["proof.log"].decode()
    matches = list(re.finditer(r"(?m)^'OMA\.solution'(?: does not depend on any axioms| depends on axioms: \[([^\]]*)\])$", log))
    check(len(matches) == 1, "one complete actual OMA.solution axiom report")
    actual_axioms = sorted(set(a.strip() for a in (matches[0].group(1) or "").replace("\n", " ").split(",") if a.strip()))
    check(set(actual_axioms) <= ALLOW_AXIOMS and "sorryAx" not in log, "actual axiom report permits only standard axioms")
    check(not re.search(r"(?m)^.*:\d+:\d+: error:", log), "no proof compiler errors")
    axioms = js("axioms.json")
    check(axioms == {"theorem": "OMA.solution", "axioms": actual_axioms, "actual_report": matches[0].group(0)},
          "saved axiom report exactly matches independently parsed compiler output")
    check(result["status"] == "accepted" and result["official_checker_verdict"] == "accepted" and
          result["checker_exit_code"] == 0 and result["guard_bytes_verified"] is True,
          "adapter acceptance includes official exit and guard binding")
    check(result["verification_key"] == key and result["axioms"] == actual_axioms, "adapter key and actual axiom binding")
    adapter_review = parse((ROOT / "ADAPTER_SOURCE_REVIEW.json").read_bytes())
    check(adapter_review["verdict"] == "pass" and adapter_review["source_commit"] == HEAD and
          adapter_review["target_id"] == TARGET,
          "exact-source adapter comparison passed against the accepted Erdos324 template")
    check(adapter_review["files"]["published-source.lean"]["sha256"] == PROOF_SHA and
          adapter_review["files"]["pinned-reduction.lean"]["git_blob"] ==
          "f2d927ee05b287659bb3b02ce45a606f44dba3e2",
          "adapter review binds exact proof and immutable checker reduction")
    report = {
        "schema_version": 1, "reviewer": "Independent hosted-artifact reviewer", "verdict": "pass",
        "scope": "independent artifact, provenance, exact-source, runtime, guard, exit, axioms, and conditional prime-interval and unboundedness target verification",
        "repository": REPO, "target_id": TARGET, "source_commit": HEAD,
        "proof_path": PROOF_PATH, "proof_sha256": PROOF_SHA, "proof_git_blob": PROOF_BLOB,
        "run_id": RUN, "job_id": JOB, "run_attempt": run["run_attempt"],
        "run_status": run["status"], "run_conclusion": run["conclusion"], "run_updated_at": run["updated_at"],
        "verification_stage": "hosted_research_source_official_verification_and_independent_artifact_audit_passed",
        "run_url": f"https://github.com/{REPO}/actions/runs/{RUN}",
        "artifact_id": metadata["id"], "artifact_sha256": digest(raw), "artifact_bytes": len(raw), "artifact_git_blob": blob(raw),
        "artifact_manifest_entries": len(expected_files), "verification_key": key,
        "checker_revision": PINS["checker_commit"], "pins": PINS,
        "runtime_versions": environment["versions"], "dependency_revisions": environment["packages"],
        "actual_axioms": actual_axioms, "actual_axiom_report": matches[0].group(0),
        "actual_checker_exit": 0, "actual_build_exit": 0, "actual_proof_exit": 0,
        "actual_compiled_sha256": digest(source + suffix), "statement_guard": guard,
        "registered_reduction_blob": "f2d927ee05b287659bb3b02ce45a606f44dba3e2",
        "formal_conjectures_dependency": {"repository": PINS["formal_conjectures_repository"], "commit": PINS["formal_conjectures_commit"], "module": "FormalConjectures.ErdosProblems.«386»", "binding": "Pinned checkout and manifest plus the exact frozen registered H1 reduction; no separate upstream module-file digest is claimed in this selected-repository-only audit."},
        "mathematical_scope": {'kind': 'unbounded_conditional_bridge', 'hypothesis': 'For every k>=2 and N, an n>=max(N,k+2) exists with squarefree choose(n,k) and prime divisors exactly a closed prime interval [a,b].', 'construction': 'p=count Prime a; q=count Prime (b+1); identify primeFactors with the image of nth Prime on Ico p q.', 'argument': 'Reconstruct the squarefree product, transport along injective prime enumeration, and contradict an upper bound using N=B+1 to obtain Frequently atTop.', 'existence_assertion_H2_proved': False, 'parent_closed': False},
        "adapter_source_review_sha256": digest((ROOT / "ADAPTER_SOURCE_REVIEW.json").read_bytes()),
        "checks_passed": len(checks), "checks": checks,
        "limitations": [
            "Actual hosted prepublication check of w01 source commit; not a later clean proof-branch head.",
            "This proves only the existing unbounded conditional H1 bridge. It assumes the arbitrarily large squarefree-binomial and prime-interval witnesses in H1; H2 existence and the forall parent remain open.",
            "No local Lean invocation, remote write, PR change or merge was performed by reviewer."
        ],
    }
    (ROOT / "INDEPENDENT_ARTIFACT_REVIEW.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({k: report[k] for k in ("verdict", "proof_sha256", "artifact_id", "artifact_sha256",
          "artifact_manifest_entries", "checks_passed", "actual_axioms", "actual_compiled_sha256", "verification_key")}, indent=2))


if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        (ROOT / "INDEPENDENT_ARTIFACT_REVIEW.json").write_text(json.dumps({
            "verdict": "fail", "error": str(error), "checks_passed": len(checks), "checks": checks,
            "reviewer": "Independent hosted-artifact reviewer", "run_id": RUN, "source_commit": HEAD,
        }, indent=2) + "\n")
        raise
