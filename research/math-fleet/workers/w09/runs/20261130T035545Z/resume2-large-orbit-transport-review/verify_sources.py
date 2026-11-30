#!/usr/bin/env python3
"""Independent frozen-byte and lexical checks. Does not run Lean."""
from pathlib import Path
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
EXPECTED = {
 "resume2-large-orbit-series/NormalSeriesTupleCertificate.lean": "a27b570c4ae822691772e3733d61291d74f0fe256ac285315c4112e34571c240",
 "resume2-large-orbit-series-review/REVIEW.json": "c7e6c3605da2718f5e0a7a1bccba014c2b84cc1e33834dd3bd064da207b89e12",
 "resume2-large-orbit-transport/NormalSeriesTransport.lean": "05923484271c56a24dbdb9dd300349a87453a0ea3dd8635df961c81a3425ea79",
 "resume2-large-orbit-transport/NormalSeriesTransport.inc": "817f7e4d956197f02815d4b4a2c97bbda1cebc0d3c04e397bc9a13534ca81f0d",
 "resume2-large-orbit-transport/TwoProjectionCertificate.lean": "8e8bbf59dda4e8cd9f31f658e88e27550ebea55ef7fe1c1ae55b8ae53f75c45b",
 "resume2-large-orbit-transport/TwoProjectionCertificate.inc": "9d1a6da196fd088e7711d4bb567d1e2e98ebcb7e33ee0a5219882298037f3d47",
 "resume2-affine/inputs/PrimitiveSolubleH3.lean": "c93eaba51600544589ef550a38e3b3638f8289cb2869dc216d0f30bfda0d8d31",
 "resume2-container-request/request.json": "4ac503295b4aa3c91bc66b24b78b1046ff3cb69acd6f55a161ae50a0b6e43999",
 "resume2-structural-request/request.json": "c7460606bc59377efcd0c474114095d6262da53cf8c68ebf142b1f0f65e9be2e",
}
records = []
for path, expected in EXPECTED.items():
    data = (ROOT / path).read_bytes()
    assert hashlib.sha256(data).hexdigest() == expected, path
    records.append({"path":path, "sha256":expected, "bytes":len(data), "lines":len(data.splitlines()), "git_blob":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()})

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


base = (ROOT / "resume2-large-orbit-series/NormalSeriesTupleCertificate.lean").read_bytes()
core = (ROOT / "resume2-large-orbit-transport/NormalSeriesTransport.inc").read_bytes()
full = (ROOT / "resume2-large-orbit-transport/NormalSeriesTransport.lean").read_bytes()
two = (ROOT / "resume2-large-orbit-transport/TwoProjectionCertificate.inc").read_bytes()
integrated = (ROOT / "resume2-large-orbit-transport/TwoProjectionCertificate.lean").read_bytes()
assert full == base + core
assert integrated == full + two
assert full.count(base)==1 and full.count(core)==1
assert integrated.count(full)==1 and integrated.count(two)==1

inventories = {}
for role, data in [("core_extension",core),("integration_extension",two),("full_transport",full),("full_integration",integrated)]:
    code = code_only(data.decode())
    inventory={
      "public_theorems":re.findall(r"(?m)^theorem\s+([\w.]+)",code),
      "definitions":re.findall(r"(?m)^(?:noncomputable\s+)?def\s+([\w.]+)",code),
    }
    inventories[role]=inventory
    for pattern in [r"\bsorry\b",r"\badmit\b",r"\baxiom\b",r"\bnative_decide\b",r"\bunsafe\b",r"\bpartial\b",r"\brun_tac\b",r"(?m)^\s*#(?:eval|check|print)\b"]:
        assert re.search(pattern,code) is None,(role,pattern)
    stack=[];closing={')':'(',']':'[','}':'{','⟩':'⟨'}
    for ch in code:
        if ch in closing.values():stack.append(ch)
        elif ch in closing:
            assert stack and stack.pop()==closing[ch],(role,ch)
    assert not stack
    if role.startswith("full"):
        assert re.findall(r"(?m)^import\s+(.+)$",code)==["Mathlib"]
        assert len(data)<262144
assert len(inventories["core_extension"]["public_theorems"])==19
assert len(inventories["core_extension"]["definitions"])==12
assert len(inventories["integration_extension"]["public_theorems"])==3
assert len(inventories["integration_extension"]["definitions"])==1
assert len(inventories["full_transport"]["public_theorems"])==39
assert len(inventories["full_integration"]["public_theorems"])==42
report={
 "reviewer":"/root/counting_formalization",
 "repository":"tharunekam/open-math-agents",
 "records":records,
 "inventories":inventories,
 "exact_core_assembly_base_plus_extension":True,
 "exact_integration_assembly_frozen_transport_plus_extension":True,
 "each_preserved_body_occurs_once":True,
 "one_shared_mathlib_import_per_standalone":True,
 "lexical_and_delimiter_checks_passed":True,
 "source_byte_limits_satisfied":True,
 "existing_56_and_58_pair_requests_unchanged":True,
 "source_modified":False,
 "compiler_executed":False,
 "kernel_checked":False,
 "actual_axiom_reports_observed":False,
 "official_checker_executed":False,
 "note":"Independent exact-byte and conservative lexical checks only, not a Lean parser or the official checker.",
}
(HERE/"BYTE_AND_POLICY_CHECK.json").write_text(json.dumps(report,indent=2)+"\n")
print("Both frozen assemblies, complete inventories, lexical checks and unchanged requests passed.")
