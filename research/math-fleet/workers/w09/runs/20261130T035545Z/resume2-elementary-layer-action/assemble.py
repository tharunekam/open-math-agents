#!/usr/bin/env python3
"""Append the action extension to an exact frozen same-repository dependency."""
from pathlib import Path
import hashlib
import importlib.util
import json
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


base_path = ROOT / "resume2-elementary-series/ElementaryNormalSeries.lean"
base = base_path.read_bytes()
assert digest(base) == "323239183d7a315301f24a8db30919d58999d9ac18f44465d1c09351085d1869"
extension_path = HERE / "ElementaryLayerAction.inc"
extension = extension_path.read_bytes()
assert digest(extension) == "50c01027d69365c9fdb0f47361987f8bbab7d69f853eb8314a995d7799b0a588"
assembled = base + b"\n" + extension
(HERE / "ElementaryLayerAction.lean").write_bytes(assembled)

adapter = ROOT / "resume2-helper-request/adapter/verify.py"
assert digest(adapter.read_bytes()) == "e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf"
spec = importlib.util.spec_from_file_location("elementary_action_adapter", adapter)
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
module.check_source_policy(assembled, "source")
assert assembled.count(base) == 1 and assembled.count(extension) == 1
assert assembled.startswith(base)
assert assembled.count(b"import Mathlib") == 1

text = extension.decode()
entries = []
for match in re.finditer(r"^(def|theorem)\s+([\w.]+)", text, re.M):
    kind, short_name = match.groups()
    start = match.start()
    first_end = text.index("\n", start)
    if text[start:first_end].endswith(" where"):
        header = text[start:first_end - len(" where")]
    else:
        header = text[start:text.index(" := by\n", start)]
    entries.append({
        "name": "ElementaryLayerAction." + short_name,
        "kind": kind,
        "ambient_binders": "{G : Type u} [Group G] {L K : Subgroup G}",
        "header_as_written": header,
        "additional_assumptions":
            ["Finite G"] if short_name == "finrank_eq_dimension" else
            ["Group.IsSolvable G"] if short_name == "linearConjugation_range_soluble" else [],
    })
declarations = {
    "namespace": "ElementaryLayerAction",
    "universe": "u",
    "opened_namespace": "ElementaryNormalSeries",
    "source_primitives_requiring_root_qualification_in_guards": [
        "ElementaryNormalSeries.ElementaryLayer",
        "ElementaryNormalSeries.ElementaryLayer.factor_normal",
        "ElementaryLayerAction.upperConjugation",
        "ElementaryLayerAction.quotientConjugation",
        "ElementaryLayerAction.factorCommGroup",
        "ElementaryLayerAction.factorModule",
        "ElementaryLayerAction.linearConjugationHom",
    ],
    "declarations": entries,
    "guard_files_created": False,
    "request_created_or_modified": False,
}
(HERE / "DECLARATIONS.json").write_text(json.dumps(declarations, indent=2) + "\n")
checks = {
    "repository": "tharunekam/open-math-agents",
    "source_sha256": digest(assembled),
    "source_bytes": len(assembled),
    "source_git_blob": hashlib.sha1(f"blob {len(assembled)}\0".encode() + assembled).hexdigest(),
    "base": {"path": "resume2-elementary-series/ElementaryNormalSeries.lean",
             "sha256": digest(base), "bytes": len(base)},
    "extension": {"path": "ElementaryLayerAction.inc", "sha256": digest(extension),
                  "bytes": len(extension)},
    "base_prefix_byte_exact": True,
    "each_component_occurs_once": True,
    "single_mathlib_import": True,
    "new_theorem_count": sum(e["kind"] == "theorem" for e in entries),
    "new_definition_count": sum(e["kind"] == "def" for e in entries),
    "bundle_theorem_count": len(re.findall(rb"^theorem\s", assembled, re.M)),
    "bundle_definition_count": len(re.findall(rb"^(?:noncomputable\s+)?def\s", assembled, re.M)),
    "unchanged_adapter_source_policy": "pass",
    "lean_compiled": False,
    "kernel_checked": False,
    "actual_axiom_report": None,
}
(HERE / "ASSEMBLY_CHECKS.json").write_text(json.dumps(checks, indent=2) + "\n")
print(json.dumps(checks))
