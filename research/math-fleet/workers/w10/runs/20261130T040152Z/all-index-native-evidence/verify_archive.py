#!/usr/bin/env python3
"""Consume the exact all-index native Lean evidence without invoking Lean.

The binding file is independently read GitHub run/artifact/source metadata.
The target inventory comes from the separate source review, not the archive.
This consumer does not run project code, install dependencies, or access a network.
"""
import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import stat
import zipfile

REPOSITORY = "tharunekam/open-math-agents"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MODULES = [
    "ParityPairing", "PartitionAlgebra", "WeightedNormalization", "CyclotomicBridge",
    "DeclarationGuards", "FiniteInvolution", "OddWeightSlice", "OddPrimeSupply",
    "ExtensionGuards", "PrimeAvoidance", "PrimorialArithmetic", "TruncatedCyclotomicPair",
    "DivisorPairing", "CyclotomicNumerator", "SmallIndexTwo", "EvenIntegrality", "EvenGuards",
    "FinitePartitionExpansion", "PrimeSupportToggle", "EulerPartitionParity", "SmallIndexThree",
    "PartitionGuards", "SeriesPrefix", "NormalizedCyclotomicUnits", "SeriesEulerFactor",
    "CyclotomicPartitionBridge", "AllIndexIntegrality", "AllIndexGuards",
]
FINAL_NAMES = [
    "OMA.Research.A086811.cyclotomicPair_eq_finiteEulerPair",
    "OMA.Research.A086811.scaledCyclotomic_is_int_ge_five",
    "OMA.Research.A086811.scaledCyclotomic_is_int",
]
RUNNER_SHA256 = "19f913197b34dd3396fbb679f20dd421d32e9afcd51ab07bdafcbd4ea9ff9ae5"
WORKFLOW_SHA256 = "73c51f55644072b69cc2b7a49a533e29091daa07ab1ff82ca27cb00d23ff5638"


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def verify(archive, source_dir, binding_path, target_path):
    binding = json.loads(binding_path.read_text())
    assert binding["repository"] == REPOSITORY
    assert re.fullmatch(r"[0-9a-f]{40}", binding["source_commit"])
    assert binding["run_status"] == "completed" and binding["run_conclusion"] == "success"
    artifact = binding["artifact"]
    assert artifact["head_sha"] == binding["source_commit"]
    assert artifact["head_branch"] == "research/math-fleet/w07"
    archive_raw = archive.read_bytes()
    assert len(archive_raw) == artifact["bytes"]
    assert "sha256:" + digest(archive_raw) == artifact["digest"]
    assert binding["verifier"]["sha256"] == RUNNER_SHA256
    assert binding["workflow"]["sha256"] == WORKFLOW_SHA256
    assert digest((source_dir / "verify_lean.py").read_bytes()) == RUNNER_SHA256
    assert digest((source_dir / "w07-research-lean.yml").read_bytes()) == WORKFLOW_SHA256

    with zipfile.ZipFile(archive) as z:
        infos = z.infolist()
        assert len(infos) == len({i.filename for i in infos})
        assert sum(i.file_size for i in infos) < 5_000_000
        files = {}
        for i in infos:
            path = PurePosixPath(i.filename)
            assert not path.is_absolute() and ".." not in path.parts
            assert not stat.S_ISLNK(i.external_attr >> 16) and not i.is_dir()
            files[i.filename] = z.read(i)
            files[i.filename].decode("utf-8")

    manifest_raw = (source_dir / "verification_manifest.json").read_bytes()
    manifest_sha256 = digest(manifest_raw)
    assert manifest_sha256 == binding["manifest"]["sha256"]
    assert git_blob(manifest_raw) == binding["manifest"]["git_blob"]
    manifest = json.loads(manifest_raw)
    assert manifest["runner_sha256"] == RUNNER_SHA256
    assert set(manifest["allowed_axioms"]) == ALLOWED
    assert manifest["pins"] == {
        "lean_version": "4.33.1",
        "lean_commit": "819816b2e0a3bf405af45ae5c7af2491d8f5bee6",
        "mathlib_commit": "0df444a360eaa60ab8c11dca51a86af692955474",
    }
    assert [s["module"] for s in manifest["sources"]] == MODULES
    expected_sources = {s["file"]: s["sha256"] for s in manifest["sources"]}
    assert set(expected_sources) == {m + ".lean" for m in MODULES}
    identities = binding["sources"]
    assert set(identities) == set(expected_sources)
    for filename, sha256 in expected_sources.items():
        raw = (source_dir / filename).read_bytes()
        assert digest(raw) == sha256 == identities[filename]["sha256"], filename
        assert git_blob(raw) == identities[filename]["git_blob"], filename
    targets = manifest["targets"]
    assert len(targets) == len(set(targets)) == 198
    assert targets == [t for s in manifest["sources"] for t in s["targets"]]
    independent_targets = json.loads(target_path.read_text())
    assert isinstance(independent_targets, list)
    assert len(independent_targets) == len(set(independent_targets)) == 198
    assert set(targets) == set(independent_targets)

    report = json.loads(files["w07_evidence/verification.json"])
    assert report["status"] == "kernel_checked_helpers" and report["exit_code"] == 0
    assert report["official_checker_run"] is False
    assert report["network_requested"] is False and report["uploads_performed"] is False
    assert report["manifest_sha256"] == manifest_sha256
    assert report["source_hashes"] == expected_sources
    checks = report["checks"]
    assert [c["module"] for c in checks] == MODULES + ["AxiomAudit"]
    for check in checks:
        assert check["exit_code"] == 0
        assert check["log"] == "logs/" + check["module"] + ".log"
        log = files["w07_evidence/" + check["log"]].decode()
        assert not re.search(r"(^|\n).*:\d+:\d+: error", log)
    expected_files = {"w07_evidence/verification.json"}
    expected_files |= {"w07_evidence/logs/" + m + ".log" for m in MODULES + ["AxiomAudit"]}
    expected_files |= {"w07_setup_evidence/" + n + ".log" for n in
                       ["bootstrap", "runtime-validation", "source-validation"]}
    assert set(files) == expected_files

    axiom_text = files["w07_evidence/logs/AxiomAudit.log"].decode()
    pattern = r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
    matches = list(re.finditer(pattern, axiom_text))
    assert len(matches) == 198
    assert not re.sub(pattern, "", axiom_text).strip(), "Unparsed axiom output"
    actual = {}
    for match in matches:
        name = match.group(1)
        assert name not in actual
        axioms = sorted(a.strip() for a in (match.group(2) or "").split(",") if a.strip())
        assert set(axioms) <= ALLOWED, (name, axioms)
        actual[name] = axioms
    assert set(actual) == set(targets)
    assert actual == report["axioms"]
    audit = "import AllIndexGuards\n\n" + "\n".join(
        "#print axioms _root_." + name for name in targets) + "\n"
    assert digest(audit.encode()) == report["generated_axiom_audit_sha256"]
    assert all(name in actual for name in FINAL_NAMES)

    setup = json.loads(files["w07_setup_evidence/source-validation.log"])
    assert setup["status"] == "bundle_validated" and setup["lean_run"] is False
    assert setup["source_hashes"] == expected_sources
    assert setup["manifest_sha256"] == manifest_sha256 and setup["declaration_count"] == 198
    runtime_before = json.loads(files["w07_setup_evidence/runtime-validation.log"])
    assert runtime_before["runtime"] == report["runtime"]
    runtime = report["runtime"]
    assert runtime["lean_version"] == "4.33.1"
    assert runtime["lean_commit"] == "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
    assert runtime["dependencies"]["mathlib"] == "0df444a360eaa60ab8c11dca51a86af692955474"
    return {
        "repository": REPOSITORY, "source_commit": binding["source_commit"],
        "run_id": binding["run_id"], "job_id": binding["job_id"],
        "artifact_id": artifact["id"], "archive_sha256": digest(archive_raw),
        "manifest_sha256": manifest_sha256, "verified": True,
        "source_modules": len(MODULES), "compile_checks": len(checks),
        "unique_axiom_reports": len(actual),
        "final_declarations": {name: actual[name] for name in FINAL_NAMES},
        "independent_target_inventory_sha256": digest(target_path.read_bytes()),
        "run_metadata_sha256": digest(binding_path.read_bytes()), "runtime": runtime,
        "files": {p: {"bytes": len(b), "sha256": digest(b)} for p, b in sorted(files.items())},
        "scope": "Independent archive/source/evidence consistency check. No additional Lean run, clean dependency rebuild, official catalogue acceptance, full nonnegativity result, or novelty claim.",
        "run_binding": "Independently observed public GitHub run/artifact/source metadata; archived proof report itself contains no commit identifier.",
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("archive", "sources", "binding", "targets", "output"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    result = verify(args.archive, args.sources, args.binding, args.targets)
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: result[k] for k in
                      ["verified", "source_modules", "compile_checks", "unique_axiom_reports"]}))
