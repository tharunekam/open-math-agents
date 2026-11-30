from pathlib import Path
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
BASE = HERE.parents[1]
DEPENDENCY = BASE / "continuation/h2-history/HostHistory.lean"
APPEND = HERE / "MatchingChoiceLift.append.lean"

ARGUMENTS = {
    "liftChoice_eq_some_iff": "host u D f t y",
    "liftChoice_injective": "host u D",
    "liftChoice_structure": "host u D f",
    "liftChoice_allowed_fresh": "host label u D A used f hlegal",
    "lift_pool_card_sum": "host u D P",
    "mem_chosen_destinations_iff": "host label u D f k y",
    "chosen_intersection_card_eq_local_count": "host label u D f k R",
    "weighted_chosen_indicator_eq_local_sum": "host label u D f y weight eligible hlegal",
    "h2_lift_pool_operations": "n C host D A used u P hlegal",
}


def binding(path):
    data = path.read_bytes()
    return {"path": str(path), "sha256": hashlib.sha256(data).hexdigest(), "bytes": len(data)}


source = APPEND.read_text()
heads = {}
for match in re.finditer(r"(?m)^theorem ([A-Za-z0-9_]+)\b", source):
    end = source.index(" := by", match.end())
    heads[match.group(1)] = source[match.start():end]
assert list(heads) == list(ARGUMENTS), (list(heads), list(ARGUMENTS))

guard = ["/-! UNCOMPILED literal original-statement guards. The eq_some and chosen-membership\n"
         "equivalences pin the full operational meaning of liftChoice and chosenDestinations.\n"
         "Only theorem names and qualification of liftChoice differ from source heads. -/\n\n"
         "noncomputable section\nopen scoped BigOperators Classical\n\n"
         "namespace FleetMatchingLiftGuard\n"]
declarations = []
head_checks = []
for name, arguments in ARGUMENTS.items():
    head = heads[name]
    guarded = head.replace(f"theorem {name}", f"theorem {name}_guard", 1)
    guarded = re.sub(r"\bliftChoice\b", "_root_.FleetMatchingLift.liftChoice", guarded)
    guard.append(guarded + " :=\n  _root_.FleetMatchingLift." + name + " " + arguments + "\n")
    restored = guarded.replace(f"theorem {name}_guard", f"theorem {name}", 1)
    restored = restored.replace("_root_.FleetMatchingLift.liftChoice", "liftChoice")
    assert restored == head
    head_checks.append({"name": name, "head_sha256": hashlib.sha256(head.encode()).hexdigest(),
                        "literal_statement_equal_modulo_name_and_qualification": True})
    declarations.append({"name": "FleetMatchingLift." + name,
                         "guard_name": "FleetMatchingLiftGuard." + name + "_guard"})
guard.append("end FleetMatchingLiftGuard\n")
for declaration in declarations:
    guard.append("#print axioms " + declaration["name"])
    guard.append("#print axioms " + declaration["guard_name"])
guard.append("\nend\n")
(HERE / "MatchingChoiceLift.guard.lean").write_text("\n".join(guard))
(HERE / "declarations.json").write_text(json.dumps(declarations, indent=2) + "\n")
(HERE / "MatchingChoiceLift.lean").write_bytes(DEPENDENCY.read_bytes() + b"\n\n" + APPEND.read_bytes())

manifest = {
    "status": "UNCOMPILED_SOURCE_CANDIDATE",
    "repository_scope": "tharunekam/open-math-agents only",
    "family": "matching_pool_to_actual_H2_optional_history_choices",
    "public_theorem_count": len(declarations),
    "compiler_or_test_run": None,
    "full_H2_closure_claim": False,
    "assembly": "Exact HostHistory.lean dependency bytes, two newline bytes, exact append bytes.",
    "dependency": binding(DEPENDENCY),
    "append": binding(APPEND),
    "source": binding(HERE / "MatchingChoiceLift.lean"),
    "guard": binding(HERE / "MatchingChoiceLift.guard.lean"),
    "declarations": binding(HERE / "declarations.json"),
    "handoff": binding(HERE / "HANDOFF.md"),
    "api_sources": binding(HERE / "API_SOURCES.json"),
    "original_H2_target": {
        "commit": "528f38f78a24a16b211dc1bb4b27fe3e1b376221",
        "path": "reductions/Erdos743.erdos_743.variants.almost_linear_degree.R2.H1.R1.lean",
        "git_blob": "66668b714da69477fcc672afcba8906d04f32be6",
        "sha256": "c48dd0360c7c6aa379fc0ce1ba091437ce5b97e0afbf563721346a3229f00328",
        "url": "https://github.com/tharunekam/open-math-agents/blob/528f38f78a24a16b211dc1bb4b27fe3e1b376221/reductions/Erdos743.erdos_743.variants.almost_linear_degree.R2.H1.R1.lean",
    },
    "guard_statement_checks": head_checks,
    "API_seams_requiring_actual_compiler": [
        "Dependent-if proof-irrelevance reduction at liftChoice",
        "Finset.card_image_of_injective and Finset.sum_image on optional-function image pools",
        "Finset.card_bij over current-host token subtypes",
        "Finset.sum_eq_single_of_mem with the unique matching preimage",
        "Original Set.Icc dependent Sigma-domain specialization",
    ],
}
(HERE / "SOURCE_FREEZE.json").write_text(json.dumps(manifest, indent=2) + "\n")
print(json.dumps({key: manifest[key] for key in ["append", "source", "guard", "declarations", "dependency"]}, indent=2))
print(json.dumps({"freeze": binding(HERE / "SOURCE_FREEZE.json")}, indent=2))
