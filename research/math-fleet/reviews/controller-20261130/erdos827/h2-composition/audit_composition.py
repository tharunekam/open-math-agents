#!/usr/bin/env python3
"""Independently reproduce the exact source-identity and reduction-closure audit.

This is not a Lean compiler and does not manufacture a kernel verdict.
"""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent
pins = json.loads((ROOT / "SOURCE_PINS.json").read_text())
records = []
sources = {}
for item in pins["files"]:
    raw = (ROOT / item["local_file"]).read_bytes()
    source = raw.decode("utf-8")
    blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    assert blob == item["git_blob"], item["local_file"]
    assert item["same_bytes_at_both_pins"] is True
    assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", source), item["local_file"]
    sources[item["local_file"]] = source
    records.append(dict(item, bytes=len(raw), sha256=hashlib.sha256(raw).hexdigest()))

T = "OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3.H2"
R = "OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H2_R1"
S = R + "_H2_R1"
assert "namespace " + R + "\n" in sources["reduction-h2-r1.lean"]
assert "theorem main : H1 → H2 → " + T + " := by" in sources["reduction-h2-r1.lean"]
assert "namespace " + S + "\n" in sources["reduction-residual-r1.lean"]
assert "theorem main : H1 → H2 → H3 → " + R + ".H2 := by" in sources["reduction-residual-r1.lean"]
expected_leaves = {
    "proof-hull.lean": R + ".H1",
    "proof-residual-h1.lean": S + ".H1",
    "proof-residual-h2.lean": S + ".H2",
    "proof-residual-h3.lean": S + ".H3",
}
for filename, expected in expected_leaves.items():
    targets = re.findall(r"theorem OMA\.solution\s*:\s*([^\n]*?)\s*:=", sources[filename])
    assert targets == [expected], (filename, targets)

# A deterministic AND/OR closure calculation over the exact audited interfaces.
# A direct integrated proof is a seed; any one complete reduction closes its
# parent (OR), but every hypothesis of that reduction is required (AND).
proved = set(expected_leaves.values())
alternatives = {
    T: [(R + ".main", [R + ".H1", R + ".H2"])],
    R + ".H2": [(S + ".main", [S + ".H1", S + ".H2", S + ".H3"])],
}
steps = []
while True:
    changed = False
    for parent, options in alternatives.items():
        if parent in proved:
            continue
        for theorem, children in options:
            if all(child in proved for child in children):
                proved.add(parent)
                steps.append({"reduction": theorem, "children": children, "conclusion": parent})
                changed = True
                break
    if not changed:
        break
assert T in proved

report = {
    "repository": pins["repository"],
    "target_id": pins["target_id"],
    "target_constant": T,
    "status": "already_closed_by_composition_of_integrated_sources",
    "main_head": "5f6ad4f06bff89441b747a758069a716ffaac40e",
    "pr16_base_head": "bd52a2fbaba43da1b990159816cfa1637ca36f15",
    "all_six_composing_sources_identical_at_main_and_pr_base": True,
    "direct_target_proof_file_absent_at_examined_main": True,
    "absence_of_direct_file_is_not_an_open_obligation": True,
    "terminal_proof_count": len(expected_leaves),
    "reduction_count": sum(len(options) for options in alternatives.values()),
    "closure_rule": "Least fixed point: direct integrated proof sources are seeds; a parent closes if at least one reduction has all of its exact hypothesis targets closed.",
    "closure_steps": steps,
    "files": records,
    "stage_of_this_audit": "independent_source_review",
    "new_kernel_run_performed": False,
    "new_acceptance_claimed": False,
    "historical_checker_limit": "Original leaf CI artifacts were not independently retrieved in this audit; integrated source identity and literal theorem interfaces were checked. No external-repository evidence was accessed.",
    "pr16_current_candidate": {
        "head": "5fbcec43d4880a051fb72b13db96e218d3c6daee",
        "source_sha256": "f3b05016ee2bd6bfac38157da28aba8d2fc22765d4e6ef12e4fb384e4f0991dd",
        "source_blob": "429bf6109c7cbc3935ef661548de91735fd13a1d",
        "official_run": 46367264747,
        "official_artifact": 15352739323,
        "official_artifact_zip_sha256": "3baa1d326afed11968ab95602f9ff3eb17e013168ef8f186956383c81756b535",
        "actual_verdict": "rejected",
        "actual_reason": "does not compile",
        "remaining_visible_failure": "noThreeOne_omissions whnf timeout at 200000 heartbeats; fourColors_noThreeOne consequently unavailable",
        "stronger_research_content": "For a tracked general-position 37-point no-rainbow configuration with the fixed-chord cap, 32967 <= 864*densePairs and consequently 39 <= densePairs. Several dense radii at one vertex are counted separately.",
        "stronger_rainbow_consequence": "The at-most-one-dense-radius hypothesis alone forces a rainbow five-set; the exact registered H2's excess and dense-vertex-count hypotheses are unused.",
        "acceptance_of_stronger_content": "not established; current full source is rejected",
    },
    "next_action": "Stop treating exact R3.H2 as open. Preserve the independent stronger argument as research; choose an unresolved exact target or complementary lemma through the existing ownership rules.",
    "parent_scope": "R3.H1 and the encompassing 37-point theorem are separate obligations; this H2 composition alone does not close them.",
    "duplicate_gate_observation": "check-proof.yml checks whether the identical direct proof file exists on main. It does not perform this compositional closure audit, which explains why the direct draft reached compilation.",
}
(ROOT / "REVIEW.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps({"status": report["status"], "target": T,
    "terminal_proof_count": len(expected_leaves), "reduction_count": len(steps),
    "all_six_sources_identical_at_main_and_pr_base": True,
    "new_kernel_run_performed": False}, indent=2))
