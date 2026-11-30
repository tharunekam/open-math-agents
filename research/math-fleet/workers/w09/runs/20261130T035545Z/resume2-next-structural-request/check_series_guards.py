#!/usr/bin/env python3
"""Prepare and check explicit guards for the frozen elementary-series source.

This is a textual full-interface and pure-policy check, never Lean compilation.
The inherited-binder table is explicit so an independent reviewer can audit it.
"""
from pathlib import Path
import hashlib
import json
import re
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
SOURCE = ROOT / "resume2-elementary-series/ElementaryNormalSeries.lean"
SOURCE_SHA = "323239183d7a315301f24a8db30919d58999d9ac18f44465d1c09351085d1869"
THEOREM_NS = "OMA.Research.ElementaryNormalSeries.TheoremGuards"
DEFINITION_NS = "OMA.Research.ElementaryNormalSeries.DefinitionGuards"


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def info(path):
    raw = path.read_bytes()
    return {"path": str(path.relative_to(ROOT)), "sha256": digest(raw),
            "bytes": len(raw), "git_blob": hashlib.sha1(
                b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


raw = SOURCE.read_bytes()
assert digest(raw) == SOURCE_SHA
adapter_path = ROOT / "resume2-helper-request/adapter/verify.py"
assert digest(adapter_path.read_bytes()) == "e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf"
adapter = runpy.run_path(str(adapter_path), run_name="series_guard_policy_check")
source = adapter["check_source_policy"](raw, "source")


def declarations(text):
    """Read this source's declaration headers, retaining letI inside result types."""
    blocks = []
    result = []
    pattern = re.compile(r"(?m)^(namespace|section|end)\b([^\n]*)|"
                         r"^(noncomputable )?(theorem|def) ([A-Za-z_][A-Za-z0-9_'.]*)\b")
    for match in pattern.finditer(text):
        command = match.group(1)
        if command:
            argument = match.group(2).strip()
            if command in ["namespace", "section"]:
                blocks.append((command, argument))
            else:
                assert blocks
                kind, expected = blocks.pop()
                assert not argument or argument == expected
            continue
        name = match.group(5)
        namespace = ".".join(b[1] for b in blocks if b[0] == "namespace")
        start = match.end()
        end = None
        for token in re.finditer(r":=|\bwhere\b", text[start:]):
            pos = start + token.start()
            line_start = text.rfind("\n", 0, pos) + 1
            line_prefix = text[line_start:pos].lstrip()
            # The only nested assignments in these fixed declaration types
            # are the canonical quotient Normal letI declarations.
            if token.group() == ":=" and line_prefix.startswith("letI "):
                continue
            end = pos
            break
        assert end is not None
        result.append({"name": namespace + "." + name, "local_name": name,
                       "kind": match.group(4), "noncomputable": bool(match.group(3)),
                       "header": text[start:end].strip()})
    assert not blocks
    return result


source_decls = declarations(source)
theorems = [d for d in source_decls if d["kind"] == "theorem"]
definitions = [d for d in source_decls if d["kind"] == "def"]
assert len(theorems) == 31
assert len(definitions) == 11

GROUP = "{G : Type u} [Group G] "
BOTH = "{G : Type u} [Group G] {B : Type v} [Group B] "
ADD = "{V : Type u} [AddCommGroup V] "
no_inherited = {
    "PrimitiveSolubleAction.exists_normal_elem_abelian",
    "ElementaryNormalSeries.mul_right_cancel_of_pos",
    "ElementaryNormalSeries.exponent_le_of_power_le",
    "ElementaryNormalSeries.exists_chain_of_card",
    "ElementaryNormalSeries.dimension_le_of_two_pow_le",
}
both_inherited = {
    "LargeOrbitTransport.normal_comap_explicit", "LargeOrbitTransport.comap_top_eq_top",
    "ElementaryNormalSeries.card_range_of_surjective",
    "ElementaryNormalSeries.card_eq_target_mul_kernel",
    "ElementaryNormalSeries.comapProjection", "ElementaryNormalSeries.comapProjectionKernelEquiv",
    "ElementaryNormalSeries.comapProjection_surjective",
    "ElementaryNormalSeries.card_comap_of_surjective",
    "ElementaryNormalSeries.pullbackLayer", "ElementaryNormalSeries.Chain.pullback",
}


def inherited(name):
    if name in no_inherited:
        return ""
    if name in both_inherited:
        return BOTH
    if name == "ElementaryNormalSeries.primeTorsionModule":
        return ADD
    return GROUP


def normalize(text):
    for namespace in ["ElementaryNormalSeries", "LargeOrbitTransport", "PrimitiveSolubleAction"]:
        text = text.replace("_root_." + namespace + ".", "")
    for field in ["prime", "dimension", "factorDimension", "factor_normal"]:
        text = text.replace("(ElementaryLayer." + field + " layer)", "layer." + field)
        text = text.replace("ElementaryLayer." + field + " layer", "layer." + field)
    text = text.replace("Type*", "Type u")
    return "".join(text.split())


names_seen = []
checks = []
for suffix, expected, namespace in [
    ("theorems", theorems, THEOREM_NS),
    ("definitions", definitions, DEFINITION_NS),
]:
    guard_path = HERE / "guards" / ("ElementaryNormalSeries." + suffix + ".guard.lean")
    guard_raw = guard_path.read_bytes()
    guard_code = adapter["check_source_policy"](guard_raw, "guard")
    guards = declarations(guard_code)
    assert len(guards) == len(expected)
    pairs = []
    type_checks = []
    for origin, guard in zip(expected, guards):
        assert guard["kind"] == origin["kind"]
        assert guard["noncomputable"] == origin["noncomputable"]
        expanded = inherited(origin["name"]) + origin["header"]
        assert normalize(expanded) == normalize(guard["header"]), origin["name"]
        assert guard["name"].startswith(namespace + ".")
        assert "_root_." + origin["name"] in guard_code
        pairs.append({"name": origin["name"], "guard_name": guard["name"]})
        type_checks.append({"source_name": origin["name"], "guard_name": guard["name"],
                            "kind": origin["kind"], "noncomputable": origin["noncomputable"],
                            "inherited_binders": inherited(origin["name"]).strip(),
                            "full_expanded_header_equal": True,
                            "normalized_header_sha256": digest(normalize(expanded).encode())})
    item = {"declarations": pairs}
    assembled, audit = adapter["assembled_bytes"](item, raw, guard_raw)
    names = [d[k] for d in pairs for k in ["name", "guard_name"]]
    assert audit == ("\n".join("#print axioms _root_." + n for n in names) + "\n").encode()
    names_seen.extend(names)
    assert len(raw) <= adapter["MAX_SOURCE_BYTES"]
    assert len(guard_raw) <= adapter["MAX_GUARD_BYTES"]
    assert len(pairs) <= 32
    (HERE / ("ElementaryNormalSeries." + suffix + ".declarations.json")).write_text(
        json.dumps(pairs, indent=2) + "\n")
    (HERE / ("ElementaryNormalSeries." + suffix + ".assembled.lean")).write_bytes(assembled)
    (HERE / ("ElementaryNormalSeries." + suffix + ".audit.lean")).write_bytes(audit)
    checks.append({"fragment": suffix, "pairs": len(pairs), "actual_reports_required": len(names),
                   "guard": info(guard_path), "full_types": type_checks,
                   "assembled_sha256": digest(assembled), "assembled_bytes": len(assembled),
                   "audit_sha256": digest(audit), "policy": "pass"})

assert len(names_seen) == len(set(names_seen)) == 84
assert len(re.findall(r"\bletI\s*:",
    (HERE / "guards/ElementaryNormalSeries.theorems.guard.lean").read_text())) == 2
review_path = ROOT / "resume2-elementary-series-review/REVIEW.json"
assert digest(review_path.read_bytes()) == "f8a6080bacc92a0b42de16fb957061e74426ca2c325ec76f1fca36b1d6c1a3f3"
report = {
    "status": "pass_textual_full_type_coverage_and_pure_policy_preflight_only",
    "source": info(SOURCE), "source_unchanged": True,
    "source_review": info(review_path), "adapter": info(adapter_path),
    "public_theorems": 31, "exact_dependency_theorems_included": 3,
    "new_source_theorems": 28, "constructive_definitions": 11,
    "all_definitions_guarded_by_named_defs": True,
    "all_42_full_expanded_type_headers_match": True,
    "two_canonical_letI_normal_structures_retained": True,
    "canonical_dimension_definitions_aliased_without_added_finiteness": True,
    "two_helpers_have_distinct_source_and_guard_report_names": True,
    "all_84_report_names_distinct": True,
    "guard_fragments": checks,
    "no_request_or_commit_binding_created": True,
    "independent_guard_review": "pending",
    "compiled": False, "kernel_checked": False, "actual_axioms_checked": False,
    "no_source_edits": True, "no_remote_actions": True,
}
(HERE / "ELEMENTARY_SERIES_GUARD_CHECK.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps({"status": report["status"], "theorem_pairs": 31, "definition_pairs": 11,
                  "expected_reports": 84, "source_unchanged": True,
                  "guards": [x["guard"] for x in checks]}, indent=2))
