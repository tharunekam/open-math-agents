#!/usr/bin/env python3
"""Independent exact-source and interface checks; no Lean invocation."""
from pathlib import Path
import hashlib
import json
import re

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
EXPECTED={
 "resume2-structural-transfer/StructuralTransfer.lean":"5bfb79c5b4e737aa7c2f8a3522fc99903a89280eddcd606eab451ccb1b184955",
 "resume2-structural-transfer/StructuralTransfer.inc":"ee94c54eb0f9bec1bc311608bff2cc1ce77b683ce1fa6f27faebce6f9baf6817",
 "resume2-support-relabelling/SupportRelabelling.lean":"5935e1e81df3a5a344bb5bbd8170cbd9080a6319dabba63405bacb59bd2558c9",
 "resume2-global-count-transfer/ElementaryContainerOverhead.lean":"220972c5d8d61e55624fbe4a3df87559c294fd591bed14ecc3de389edd4f5ab9",
 "resume2-global-count-transfer/GlobalSolubleCountTransfer.inc":"d0bf669eaeccfe7eb8460cda9868215540e7f8fff5732ba59894d942b8d0b611",
 "resume2-global-count-transfer-review/REVIEW.json":"52d34793e47bd169a44a9678a61bf74e139178721c25f2cc08cd727fdf05348b",
 "fleet-resume/target-reduction.lean":"a1dd496150dc4c80083fef30c8eacaaf2383a80ffc4997f309982b26d237e6c5",
 "resume2-container-request/request.json":"4ac503295b4aa3c91bc66b24b78b1046ff3cb69acd6f55a161ae50a0b6e43999",
 "resume2-structural-request/request.json":"c7460606bc59377efcd0c474114095d6262da53cf8c68ebf142b1f0f65e9be2e",
}
records=[]
for path,expected in EXPECTED.items():
 data=(ROOT/path).read_bytes()
 assert hashlib.sha256(data).hexdigest()==expected,path
 records.append({"path":path,"sha256":expected,"bytes":len(data),"lines":len(data.splitlines()),"git_blob":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()})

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


full=(ROOT/"resume2-structural-transfer/StructuralTransfer.lean").read_text()
ext=(ROOT/"resume2-structural-transfer/StructuralTransfer.inc").read_text()
body_paths=["resume2-support-relabelling/SupportRelabelling.lean","resume2-global-count-transfer/ElementaryContainerOverhead.lean","resume2-global-count-transfer/GlobalSolubleCountTransfer.inc","resume2-structural-transfer/StructuralTransfer.inc"]
bodies=[]
for index,path in enumerate(body_paths):
 text=(ROOT/path).read_text()
 if index<2:
  assert text.startswith("import Mathlib\n")
  text=text[len("import Mathlib\n"):]
 bodies.append(text.strip())
assert full=="import Mathlib\n\n"+"\n\n".join(bodies)+"\n"
assert all(full.count(body)==1 for body in bodies)
code=code_only(full);newcode=code_only(ext)
for pattern in [r"\bsorry\b",r"\badmit\b",r"\baxiom\b",r"\bnative_decide\b",r"\bunsafe\b",r"\bpartial\b",r"\brun_tac\b",r"(?m)^\s*#(?:eval|check|print)\b"]:
 assert re.search(pattern,code) is None,pattern
assert re.findall(r"(?m)^import\s+(.+)$",code)==["Mathlib"]
assert "open scoped Classical" in newcode
stack=[];closing={')':'(',']':'[','}':'{','⟩':'⟨'}
for ch in code:
 if ch in closing.values():stack.append(ch)
 elif ch in closing:assert stack and stack.pop()==closing[ch]
assert not stack
assert len(full.encode())<262144
names=re.findall(r"(?m)^theorem\s+(\w+)",newcode)
assert names==["ker_eq_bot_of_injective","actual_large_image_tuple","actual_large_image_uniform_budget","per_container_transfer_of_order_and_large","target_H2_of_order_and_large"]
assert re.findall(r"(?m)^def\s+(\w+)",newcode)==["FinLargeOrbitTupleBound"]

target=(ROOT/"fleet-resume/target-reduction.lean").read_text().split("def H2 : Prop :=\n",1)[1].split("\n\n/--",1)[0]
conclusion=ext.split("theorem target_H2_of_order_and_large",1)[1].split("(hlarge : ∃ C : ℕ, FinLargeOrbitTupleBound C) :\n",1)[1].split(" := by\n",1)[0]
# The only bound-variable spelling change in the target conclusion is i -> x.
conclusion=conclusion.replace("∀ x : Fin n,", "∀ i : Fin n,").replace("MulAction.orbit D x)","MulAction.orbit D i)")
normalize=lambda t:re.sub(r"\s+"," ",t).strip()
assert normalize(target)==normalize(conclusion)
report={
 "reviewer":"/root/counting_formalization","repository":"tharunekam/open-math-agents",
 "records":records,"exact_four_body_assembly":True,"each_body_occurs_once":True,
 "one_shared_mathlib_import":True,"explicit_classical_scope_preserved":True,
 "new_public_theorems":names,"new_definitions":["FinLargeOrbitTupleBound"],
 "target_conclusion_matches_exact_H2_modulo_whitespace_and_local_binder_alpha_renaming":True,
 "alpha_renaming":"Only local orbit-bound binder x renamed to i for text comparison.",
 "order_and_large_tuple_premises_remain_explicit":True,
 "lexical_and_delimiter_checks_passed":True,"source_within_existing_byte_limit":True,
 "existing_56_and_58_pair_requests_unchanged":True,"source_modified":False,
 "compiler_executed":False,"kernel_checked":False,"actual_axiom_reports_observed":False,
 "official_checker_executed":False,"note":"Exact-byte and lexical checks only; no parser or kernel verdict."
}
(HERE/"BYTE_AND_INTERFACE_CHECKS.json").write_text(json.dumps(report,indent=2)+"\n")
print("Exact assembly, five-body inventory, target alpha-equivalence and unchanged requests checked.")
