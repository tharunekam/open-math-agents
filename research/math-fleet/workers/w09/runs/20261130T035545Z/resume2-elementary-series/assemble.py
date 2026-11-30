#!/usr/bin/env python3
"""Assemble only same-repository, hash-pinned proof inputs; run no Lean."""
from pathlib import Path
import hashlib
import importlib.util
import json
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def pinned(relative, expected):
    raw = (ROOT / relative).read_bytes()
    assert digest(raw) == expected, (relative, digest(raw))
    return raw.decode()


primitive = pinned(
    "resume2-primitive/PrimitiveSolubleRegular.lean",
    "7a0fef8590b57e91ddf096ccdb246db5feff654360ccf43d93fd09ec87bb4604",
)
transport = pinned(
    "resume2-large-orbit-transport/NormalSeriesTransport.inc",
    "817f7e4d956197f02815d4b4a2c97bbda1cebc0d3c04e397bc9a13534ca81f0d",
)
normal = transport[
    transport.index("theorem normal_comap_explicit"):
    transport.index("\ntheorem normal_inf_explicit")
]
top = transport[
    transport.index("theorem comap_top_eq_top"):
    transport.index("\n/-- A quotient certificate starts")
]
elementary = primitive[
    primitive.index("theorem exists_normal_elem_abelian "):
    primitive.index("\n/-- A transitive action on a nontrivial set")
]
dependencies = (
    "/-! Exact theorem-body excerpts from reviewed same-repository inputs. -/\n\n"
    "namespace LargeOrbitTransport\n\nuniverse u v\n"
    "variable {G : Type u} [Group G] {B : Type v} [Group B]\n\n"
    + normal + "\n" + top
    + "\nend LargeOrbitTransport\n\n"
    "namespace PrimitiveSolubleAction\n\n"
    "open scoped Classical commutatorElement\n\n"
    + elementary + "\nend PrimitiveSolubleAction\n"
)
(HERE / "ReviewedNormalInputs.inc").write_text(dependencies)
parts = ["ReviewedNormalInputs.inc", "ElementaryFactorSeries.inc",
         "ElementaryFactorInterpretation.inc", "ElementarySeriesExistence.inc"]
assembled = b"import Mathlib\n\n" + b"\n".join((HERE / p).read_bytes() for p in parts)
(HERE / "ElementaryNormalSeries.lean").write_bytes(assembled)

adapter = ROOT / "resume2-helper-request/adapter/verify.py"
assert digest(adapter.read_bytes()) == "e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf"
spec = importlib.util.spec_from_file_location("elementary_review_adapter", adapter)
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
module.check_source_policy(assembled, "source")
text = assembled.decode()
theorems = re.findall(r"^theorem\s+([\w.]+)", text, re.M)
definitions = re.findall(r"^(?:noncomputable\s+)?def\s+([\w.]+)", text, re.M)
assert len(theorems) == len(set(theorems))
assert text.count("import Mathlib") == 1
assert all(text.count(piece) == 1 for piece in (normal, top, elementary))
assert all(assembled.count((HERE / p).read_bytes()) == 1 for p in parts)
result = {
    "repository": "tharunekam/open-math-agents",
    "source_sha256": digest(assembled),
    "source_bytes": len(assembled),
    "components": [{"path": p, "sha256": digest((HERE / p).read_bytes()),
                    "bytes": (HERE / p).stat().st_size} for p in parts],
    "exact_reused_theorems": [
        "LargeOrbitTransport.normal_comap_explicit",
        "LargeOrbitTransport.comap_top_eq_top",
        "PrimitiveSolubleAction.exists_normal_elem_abelian",
    ],
    "theorem_count": len(theorems),
    "new_theorem_count": len(theorems) - 3,
    "theorem_names_in_source_order": theorems,
    "definition_count": len(definitions),
    "definition_names_in_source_order": definitions,
    "new_structures": ["ElementaryNormalSeries.ElementaryLayer"],
    "new_inductives": ["ElementaryNormalSeries.Chain"],
    "all_components_occur_once": True,
    "reused_theorem_bytes_unchanged": True,
    "single_mathlib_import": True,
    "unchanged_adapter_source_policy": "pass",
    "lean_compiled": False,
    "kernel_checked": False,
    "actual_axiom_report": None,
}
(HERE / "ASSEMBLY_CHECKS.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps({k: result[k] for k in ("source_sha256", "source_bytes",
    "theorem_count", "new_theorem_count", "definition_count",
    "unchanged_adapter_source_policy", "lean_compiled")}))
