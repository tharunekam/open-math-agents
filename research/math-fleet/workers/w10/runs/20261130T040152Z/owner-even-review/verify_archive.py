#!/usr/bin/env python3
"""Independently consume the frozen public even-index Lean evidence archive.

This does not invoke Lean. Supply the exact source directory from the pinned
same-repository commit and the artifact ZIP obtained from its successful run.
"""
import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import stat
import zipfile

REPOSITORY = "tharunekam/open-math-agents"
COMMIT = "e4a884b2acd629840d40532801c87c9a497bd891"
RUN = 46357410448
ARTIFACT = 15349485453
ZIP_SHA256 = "a7b3e68d6bb153c0061a4b37c2e67946039f621dfcb993c7a81445d752c1428b"
MANIFEST_SHA256 = "24379472803db0b6fb1e3318a855fa241b1912128c87e6c294ef58da44f59635"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def verify(archive, source_dir):
    raw = archive.read_bytes()
    assert digest(raw) == ZIP_SHA256, "Unexpected artifact digest"
    with zipfile.ZipFile(archive) as z:
        infos = z.infolist()
        assert len(infos) == len({i.filename for i in infos})
        assert sum(i.file_size for i in infos) < 5_000_000
        files = {}
        for i in infos:
            p = PurePosixPath(i.filename)
            assert not p.is_absolute() and ".." not in p.parts
            assert not stat.S_ISLNK(i.external_attr >> 16)
            assert not i.is_dir()
            files[i.filename] = z.read(i)
            files[i.filename].decode("utf-8")

    manifest_raw = (source_dir / "verification_manifest.json").read_bytes()
    assert digest(manifest_raw) == MANIFEST_SHA256
    manifest = json.loads(manifest_raw)
    report = json.loads(files["w07_evidence/verification.json"])
    assert report["status"] == "kernel_checked_helpers" and report["exit_code"] == 0
    assert report["official_checker_run"] is False
    assert report["manifest_sha256"] == MANIFEST_SHA256
    modules = [entry["module"] for entry in manifest["sources"]]
    assert len(modules) == 17 and len(set(modules)) == 17
    expected_sources = {e["file"]: e["sha256"] for e in manifest["sources"]}
    assert report["source_hashes"] == expected_sources
    for filename, expected in expected_sources.items():
        assert digest((source_dir / filename).read_bytes()) == expected, filename
    targets = manifest["targets"]
    assert len(targets) == len(set(targets)) == 114
    assert targets == [name for e in manifest["sources"] for name in e["targets"]]
    checks = report["checks"]
    assert [c["module"] for c in checks] == modules + ["AxiomAudit"]
    for c in checks:
        assert c["exit_code"] == 0
        assert c["log"] == "logs/" + c["module"] + ".log"
        log = files["w07_evidence/" + c["log"]].decode()
        assert not re.search(r"(^|\n).*:\d+:\d+: error", log)
    expected_files = {"w07_evidence/verification.json"}
    expected_files |= {"w07_evidence/logs/" + m + ".log" for m in modules + ["AxiomAudit"]}
    expected_files |= {"w07_setup_evidence/" + n + ".log" for n in
                       ["bootstrap", "runtime-validation", "source-validation"]}
    assert set(files) == expected_files

    axiom_text = files["w07_evidence/logs/AxiomAudit.log"].decode()
    pattern = r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
    matches = list(re.finditer(pattern, axiom_text))
    assert len(matches) == 114
    assert not re.sub(pattern, "", axiom_text).strip(), "Unparsed axiom output"
    actual = {}
    for match in matches:
        name = match.group(1)
        assert name not in actual
        ax = sorted(a.strip() for a in (match.group(2) or "").split(",") if a.strip())
        assert set(ax) <= ALLOWED, (name, ax)
        actual[name] = ax
    assert set(actual) == set(targets)
    assert actual == report["axioms"]
    audit = "import EvenGuards\n\n" + "\n".join(
        "#print axioms _root_." + name for name in targets) + "\n"
    assert digest(audit.encode()) == report["generated_axiom_audit_sha256"]
    final_name = "OMA.Research.A086811.scaledCyclotomic_is_int_of_even"
    assert set(actual[final_name]) == ALLOWED

    setup = json.loads(files["w07_setup_evidence/source-validation.log"])
    assert setup["status"] == "bundle_validated" and setup["lean_run"] is False
    assert setup["source_hashes"] == expected_sources
    assert setup["manifest_sha256"] == MANIFEST_SHA256 and setup["declaration_count"] == 114
    runtime_before = json.loads(files["w07_setup_evidence/runtime-validation.log"])
    assert runtime_before["runtime"] == report["runtime"]
    runtime = report["runtime"]
    assert runtime["lean_version"] == "4.33.1"
    assert runtime["lean_commit"] == "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
    assert runtime["dependencies"]["mathlib"] == "0df444a360eaa60ab8c11dca51a86af692955474"
    return {
        "repository": REPOSITORY, "commit": COMMIT, "run_id": RUN,
        "artifact_id": ARTIFACT, "archive_sha256": ZIP_SHA256,
        "manifest_sha256": MANIFEST_SHA256, "verified": True,
        "source_modules": len(modules), "compile_checks": len(checks),
        "unique_axiom_reports": len(actual), "final_declaration": final_name,
        "final_axioms": actual[final_name], "runtime": runtime,
        "files": {p: {"bytes": len(b), "sha256": digest(b)} for p, b in sorted(files.items())},
        "scope": "Independent archive/source/evidence consistency check; no additional Lean run, clean dependency rebuild, official catalogue acceptance, full sign result, or novelty claim.",
        "run_binding": "Public GitHub artifact metadata and job status independently read at this exact commit; the archived report itself contains no commit identifier.",
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, required=True)
    parser.add_argument("--sources", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    result = verify(args.archive, args.sources)
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: result[k] for k in
                      ["verified", "source_modules", "compile_checks", "unique_axiom_reports"]}))
