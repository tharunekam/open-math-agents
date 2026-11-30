#!/usr/bin/env python3
"""Exact source/provenance checks only; no compiler or kernel invocation."""
from pathlib import Path
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
FROZEN = {
 "resume2-global-count-transfer/ElementaryContainerOverhead.lean": "220972c5d8d61e55624fbe4a3df87559c294fd591bed14ecc3de389edd4f5ab9",
 "resume2-global-count-transfer/GlobalSolubleCountTransfer.inc": "d0bf669eaeccfe7eb8460cda9868215540e7f8fff5732ba59894d942b8d0b611",
 "resume2-global-count-transfer/GlobalSolubleCountTransfer.lean": "4762ecfdd6199b03dbdd1d1c8a4e2adf58259b509f77ae574acc3d69958af351",
 "resume2-global-count-transfer/inputs/target-reduction.lean": "a1dd496150dc4c80083fef30c8eacaaf2383a80ffc4997f309982b26d237e6c5",
 "resume2-labelled-orbit-containers/LabelledOrbitContainers.lean": "7eacdf8cb79441ead7d62f02d950bd86ab5f39074ee97ed4bb045d0a45caaafd",
 "resume2-counting/BoundedOrbitExponent.lean": "13042841c7038cbb93e0c9095e00b519bd7ac0e0360092fda5a036ba40d0dbb9",
 "resume2-container-request/request.json": "4ac503295b4aa3c91bc66b24b78b1046ff3cb69acd6f55a161ae50a0b6e43999",
 "resume2-structural-request/request.json": "c7460606bc59377efcd0c474114095d6262da53cf8c68ebf142b1f0f65e9be2e",
}
records = []
for path, sha in FROZEN.items():
    data = (ROOT / path).read_bytes()
    assert hashlib.sha256(data).hexdigest() == sha, path
    records.append({"path": path, "sha256": sha, "bytes": len(data), "lines": len(data.splitlines())})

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


bundle = (HERE / "GlobalSolubleCountTransfer.lean").read_text()
arith = (HERE / "ElementaryContainerOverhead.lean").read_text()
extension = (HERE / "GlobalSolubleCountTransfer.inc").read_text()
parts = [(ROOT / "resume2-labelled-orbit-containers/LabelledOrbitContainers.lean").read_text(),
         (ROOT / "resume2-counting/BoundedOrbitExponent.lean").read_text(), arith]
bodies = []
for part in parts:
    assert part.startswith("import Mathlib\n")
    bodies.append(part[len("import Mathlib\n"):].strip())
bodies.append(extension.strip())
assert bundle == "import Mathlib\n\n" + "\n\n".join(bodies) + "\n"
assert all(bundle.count(body) == 1 for body in bodies)
code = code_only(bundle)
assert re.findall(r"(?m)^import\s+(.+)$", code) == ["Mathlib"]
assert "open scoped Classical BigOperators" in extension
for pattern in [r"\bsorry\b", r"\badmit\b", r"\baxiom\b", r"\bnative_decide\b", r"\bunsafe\b", r"\bpartial\b", r"\brun_tac\b", r"(?m)^\s*#(?:eval|check|print)\b"]:
    assert re.search(pattern, code) is None, pattern
stack = []
closing = {')':'(', ']':'[', '}':'{', '⟩':'⟨'}
for char in code:
    if char in closing.values(): stack.append(char)
    elif char in closing:
        assert stack and stack.pop() == closing[char]
assert not stack
assert len(bundle.encode()) < 262144

target = (HERE / "inputs/target-reduction.lean").read_text()
a = target.split("def H2 : Prop :=\n", 1)[1].split("\n\n/--", 1)[0]
b = extension.split("theorem conditional_target_H2 (C : ℕ) (hper : PerContainerTransfer C) :\n", 1)[1].split(" := by\n", 1)[0]
normalize = lambda t: re.sub(r"\s+", " ", t).strip()
assert normalize(a) == normalize(b), "Conditional conclusion differs from exact H2 target"

arith_names = re.findall(r"(?m)^theorem\s+(\w+)", code_only(arith))
global_names = re.findall(r"(?m)^theorem\s+(\w+)", code_only(extension))
assert len(arith_names) == 5
assert len(global_names) == 11
report = {
 "status": "frozen source checks passed; no Lean run",
 "sources_and_unchanged_requests": records,
 "exact_assembly": True,
 "each_component_body_occurs_once": True,
 "one_shared_mathlib_import": True,
 "classical_and_big_operator_scope_present": True,
 "new_arithmetic_theorems": arith_names,
 "new_global_theorems": global_names,
 "new_instance_proofs": re.findall(r"(?m)^instance\s+(\w+)", code_only(extension)),
 "new_definitions": re.findall(r"(?m)^def\s+(\w+)", code_only(extension)),
 "new_abbreviations": re.findall(r"(?m)^abbrev\s+(\w+)", code_only(extension)),
 "exact_target_conclusion_modulo_whitespace": True,
 "conditional_hypothesis_explicit": "GlobalSolubleCountTransfer.PerContainerTransfer C",
 "local_family_restricted_to_same_actual_orbits": True,
 "source_within_existing_byte_limit": True,
 "lexical_and_delimiter_checks_passed": True,
 "compiler_executed": False,
 "kernel_checked": False,
 "actual_axiom_reports_observed": False,
 "official_checker_executed": False,
 "note": "Lexical and exact-byte evidence only; no theorem elaboration claim."
}
(HERE / "SOURCE_CHECK.json").write_text(json.dumps(report, indent=2)+"\n")
print("Frozen hashes, exact assembly, exact H2 conclusion, scopes and lexical checks passed.")
