#!/usr/bin/env python3
"""Independent byte/assembly checks only. Does not invoke Lean."""
from pathlib import Path
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
EXPECTED = {
    "resume2-labelled-orbit-containers/LabelledOrbitContainers.lean": "7eacdf8cb79441ead7d62f02d950bd86ab5f39074ee97ed4bb045d0a45caaafd",
    "resume2-labelled-orbit-containers/LabelledOrbitContainers.inc": "d6e479b8bd4c02bb45a9d50dd0db0cb38a8dc471d499e2d3e8c0109d77e6c181",
    "resume2-labelled-orbit-count/LabelledOrbitFamilyCount.lean": "84511bd355807e963c058342fc5517efd757ededdb12f1700cf8774a78a4b3d3",
    "resume2-orbit-assembly/OrbitProductExtension.lean": "5c61433d52f952ae3eb0e03ccfa5e6eb9870d1b0ba162d3ecdce63af32786977",
    "resume2-orbit-assembly/ActualOrbitCoordinatesExtension.lean": "242c6585311b968f9c7f1a397a8ed9d38230900c95192bd7e33c54f9aa2fd79a",
    "resume2-labelled-orbit-count-review/REVIEW.json": "3850c4e684734d01d45c77193c9e9e3429c0616127996fd046cab1df9328244d",
    "resume2-orbit-assembly-review/REVIEW.json": "6ff7370851e8d6fd94b7f91e513a2643dd442f15369f48f47bfa2e552ae96458",
    "resume2-container-request/request.json": "4ac503295b4aa3c91bc66b24b78b1046ff3cb69acd6f55a161ae50a0b6e43999",
    "resume2-structural-request/request.json": "c7460606bc59377efcd0c474114095d6262da53cf8c68ebf142b1f0f65e9be2e",
}

def record(path):
    data = (ROOT / path).read_bytes()
    sha = hashlib.sha256(data).hexdigest()
    assert sha == EXPECTED[path], (path, sha)
    return {
        "path": path, "sha256": sha,
        "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
        "bytes": len(data), "lines": len(data.splitlines()),
    }

records = [record(path) for path in EXPECTED]
bundle_path = "resume2-labelled-orbit-containers/LabelledOrbitContainers.lean"
extension_path = "resume2-labelled-orbit-containers/LabelledOrbitContainers.inc"
bundle = (ROOT / bundle_path).read_text()
extension = (ROOT / extension_path).read_text()
input_paths = [
    "resume2-labelled-orbit-count/LabelledOrbitFamilyCount.lean",
    "resume2-orbit-assembly/OrbitProductExtension.lean",
    "resume2-orbit-assembly/ActualOrbitCoordinatesExtension.lean",
]
bodies = []
for i, path in enumerate(input_paths):
    body = (ROOT / path).read_text()
    if i == 0:
        assert body.startswith("import Mathlib\n")
        body = body[len("import Mathlib\n"):]
    bodies.append(body.strip())
bodies.append(extension.strip())
reconstructed = "import Mathlib\n\n" + "\n\n".join(bodies) + "\n"
assert bundle == reconstructed, "Assembly differs from independently reconstructed bytes"
assert all(bundle.count(body) == 1 for body in bodies)

# Strip Lean comments and strings for conservative lexical checks, preserving lines.
def code_only(source):
    out = []
    i = 0
    depth = 0
    string = False
    while i < len(source):
        if depth:
            if source.startswith("/-", i):
                depth += 1; out.extend("  "); i += 2
            elif source.startswith("-/", i):
                depth -= 1; out.extend("  "); i += 2
            else:
                out.append("\n" if source[i] == "\n" else " "); i += 1
        elif string:
            if source[i] == "\\" and i + 1 < len(source):
                out.extend("  "); i += 2
            elif source[i] == '"':
                string = False; out.append(" "); i += 1
            else:
                out.append("\n" if source[i] == "\n" else " "); i += 1
        elif source.startswith("/-", i):
            depth = 1; out.extend("  "); i += 2
        elif source.startswith("--", i):
            end = source.find("\n", i)
            if end < 0: end = len(source)
            out.extend(" " * (end-i)); i = end
        elif source[i] == '"':
            string = True; out.append(" "); i += 1
        else:
            out.append(source[i]); i += 1
    assert depth == 0 and not string
    return "".join(out)

ext_code = code_only(extension)
all_code = code_only(bundle)
expected_theorems = [
    "mem_conjugate_iff", "conjugate_orbit_iff", "localContainer_isSolvable",
    "localContainer_transitive", "container_isSolvable", "container_orbit_iff",
    "container_orbitRelation_eq", "card_family_le", "family_isSolvable",
    "fixed_label_absorbs_equiv", "totalEquiv_orbitRelation", "covers_soluble_exact_partition",
    "covers_soluble_exact_orbit_relation", "covers_soluble_same_orbits",
    "family_covers_soluble", "labelled_orbit_container_family", "container_zero_eq_top",
    "card_family_zero",
]
found = re.findall(r"(?m)^theorem\s+(\w+)", ext_code)
assert found == expected_theorems, found
assert re.findall(r"(?m)^(?:noncomputable\s+)?def\s+(\w+)", ext_code) == [
    "localEquiv", "localContainer", "container", "family"]
assert re.findall(r"(?m)^abbrev\s+(\w+)", ext_code) == ["LabelledIndex"]
assert re.findall(r"(?m)^instance\s+(\w+)", ext_code) == ["family_finite"]
assert re.findall(r"(?m)^import\s+(.+)$", all_code) == ["Mathlib"]
assert "open scoped Classical" in ext_code
for forbidden in [r"\bsorry\b", r"\badmit\b", r"\baxiom\b", r"\bnative_decide\b",
                  r"\bunsafe\b", r"\bpartial\b", r"\brun_tac\b", r"(?m)^\s*#(?:eval|check|print)\b"]:
    assert re.search(forbidden, all_code) is None, forbidden

# Delimiter scan is a lexical sanity check, not a parser or proof checker.
stack = []
closing = {')': '(', ']': '[', '}': '{', '⟩': '⟨'}
for ch in all_code:
    if ch in closing.values(): stack.append(ch)
    elif ch in closing:
        assert stack and stack.pop() == closing[ch], ch
assert not stack
assert len(bundle.encode()) < 262144

report = {
    "reviewer": "/root/counting_formalization",
    "repository": "tharunekam/open-math-agents",
    "records": records,
    "independent_exact_assembly": True,
    "each_normalized_dependency_and_extension_body_occurs_once": True,
    "one_shared_mathlib_import": True,
    "new_public_theorems": found,
    "new_definitions": ["localEquiv", "localContainer", "container", "family"],
    "new_abbreviations": ["LabelledIndex"],
    "new_instance_proofs": ["family_finite"],
    "explicit_classical_scope_preserved": True,
    "conservative_lexical_checks_passed": True,
    "delimiter_sanity_check_passed": True,
    "source_bytes_below_existing_262144_limit": True,
    "existing_56_and_58_pair_requests_unchanged": True,
    "source_files_modified": False,
    "compiler_executed": False,
    "kernel_checked": False,
    "actual_axiom_reports_observed": False,
    "note": "These are independent lexical and byte checks, not the official adapter or Lean checker.",
}
(HERE / "BYTE_AND_POLICY_CHECK.json").write_text(json.dumps(report, indent=2) + "\n")
print("Independent frozen-source, exact-assembly, declaration, lexical and request-preservation checks passed.")
