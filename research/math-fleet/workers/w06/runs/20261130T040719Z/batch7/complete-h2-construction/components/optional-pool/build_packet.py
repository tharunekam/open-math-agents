from pathlib import Path
import hashlib
import json

HERE = Path(__file__).resolve().parent
BASE = HERE.parents[1]


def bind(path):
    data = path.read_bytes()
    return {"path": str(path), "sha256": hashlib.sha256(data).hexdigest(), "bytes": len(data)}


prototype = (HERE / "OPTIONAL_POOL_STATEMENT.txt").read_text().rstrip()
append = ((HERE / "H2OptionalPool.private.lean").read_text() + "\n" + prototype +
          (HERE / "H2OptionalPool.proof.lean").read_text())
(HERE / "H2OptionalPool.append.lean").write_text(append)

increment = """(match test with
          | Sum.inl (v, k) => if u < v then
              ((D v ∩ A k ∩ (Finset.univ.filter fun y => ∃ x,
                label x = k ∧ tokHost x = u ∧ choice x = some y)).card : ℝ)
            else 0
          | Sum.inr (v, y) => if u < v ∧ y ∈ D v then
              ∑ k : Set.Icc 2 n, if y ∈ A k ∧
                y ∈ (Finset.univ.filter fun z => ∃ x,
                  label x = k ∧ tokHost x = u ∧ choice x = some z)
                then (w v k : ℝ) else 0
            else 0)"""
allowance = """(match test with
            | Sum.inl (v, k) => if u < v then
                (4 / (μ * p * (n : ℝ))) * (w u k : ℝ) * ((D u ∩ D v).card : ℝ)
              else 0
            | Sum.inr (v, y) => if u < v ∧ y ∈ D v ∧ y ∈ D u then
                (4 / (μ * p * (n : ℝ))) *
                  (∑ k : Set.Icc 2 n,
                    if y ∈ A k then (w v k : ℝ) * (w u k : ℝ) else 0)
              else 0)"""
original_increment = "FleetH2Construction.increment D A w tokHost label u choice test"
original_allowance = "FleetH2Construction.allowance μ p D A w u test"
assert prototype.count(original_increment) == 3
assert prototype.count(original_allowance) == 1
guard_head = prototype.replace("theorem exists_optional_pool", "theorem exists_optional_pool_guard", 1)
guard_head = guard_head.replace(original_increment, increment).replace(original_allowance, allowance)
guard = ("/-! UNCOMPILED original-domain guard. Every increment/allowance and chosen-set\n"
         "definition is expanded literally; the original Nat.card weights remain explicit. -/\n\n"
         "noncomputable section\nopen scoped BigOperators Classical\n\n"
         "namespace FleetH2OptionalPoolGuard\n\n" + guard_head + " := by\n"
         "  have h := _root_.FleetH2OptionalPool.exists_optional_pool\n"
         "    n μ p d C host D A hμ hμOne hp hpSmall hW hWsmall hsize hsource\n"
         "    u used old holdused hrowLoss hcolLoss\n"
         "  simpa only [FleetH2Construction.increment, FleetH2Construction.chosenAt,\n"
         "    FleetH2Construction.allowance, Finset.filter_congr_decidable] using h\n\n"
         "end FleetH2OptionalPoolGuard\n\n"
         "#print axioms FleetH2OptionalPool.exists_optional_pool\n"
         "#print axioms FleetH2OptionalPoolGuard.exists_optional_pool_guard\n\nend\n")
(HERE / "H2OptionalPool.guard.lean").write_text(guard)
declarations = [{"name": "FleetH2OptionalPool.exists_optional_pool",
                 "guard_name": "FleetH2OptionalPoolGuard.exists_optional_pool_guard"}]
(HERE / "declarations.json").write_text(json.dumps(declarations, indent=2) + "\n")

components = [
    (BASE / "fleet_w01_w05/h2-local-host-pool-continuation/H2LocalHostPool.lean", False),
    (BASE / "continuation/h2-history/HostHistory.lean", True),
    (BASE / "fleet_w01_w05/h2-choice-lift-continuation/MatchingChoiceLift.append.lean", False),
    (BASE / "fleet_w06_w10/continuation/matching_damage/MatchingPoolDamage.lean", True),
    (BASE / "fleet_control/continuation/h2_local_statistics/H2LocalPoolStatistics.append.lean", False),
]
parts = []
dependencies = []
selections = []
for path, remove_import in components:
    data = path.read_bytes()
    if remove_import:
        assert data.startswith(b"import Mathlib\n")
        data = data[len(b"import Mathlib\n"):]
    parts.append(data)
    dependencies.append({**bind(path), "transformation": "Remove only one leading import Mathlib line"
                         if remove_import else "none"})
    selections.append({"source": bind(path),
                       "source_lines_inclusive": [2 if remove_import else 1, len(path.read_bytes().splitlines())],
                       "selected_sha256": hashlib.sha256(data).hexdigest(), "selected_bytes": len(data),
                       "transformation": dependencies[-1]["transformation"]})

test_source = BASE / "continuation/h2-test-budget/H2TestBudget.append.lean"
test_line = "abbrev Test (n : ℕ) := (Fin n × Set.Icc 2 n) ⊕ (Fin n × Fin n)"
assert test_line in test_source.read_text().splitlines()
test_fragment = "namespace FleetH2TestBudget\n\n" + test_line + "\n\nend FleetH2TestBudget\n"
(HERE / "TestDefinition.lean").write_text(test_fragment)
parts.append(test_fragment.encode())
test_line_number = test_source.read_text().splitlines().index(test_line) + 1
selections.append({"source": bind(test_source), "source_lines_inclusive": [test_line_number, test_line_number],
                   "selected_declaration_sha256": hashlib.sha256((test_line + "\n").encode()).hexdigest(),
                   "selected_sha256": hashlib.sha256(test_fragment.encode()).hexdigest(),
                   "selected_bytes": len(test_fragment.encode()),
                   "transformation": "Exact single Test abbreviation; add only its namespace open/close and blank separators."})
dependencies.append({**bind(test_source),
                     "transformation": "Extract only the exact Test abbreviation, adding namespace boundaries; no theorem copied.",
                     "extracted_fragment": bind(HERE / "TestDefinition.lean")})

accounting = BASE / "fleet_w06_w10/continuation/h2_concrete_accounting/H2ConcreteAccounting.append.lean"
accounting_data = accounting.read_bytes()
accounting_stop = accounting_data.index(b"private theorem row_allowance_eq")
accounting_prefix = accounting_data[:accounting_stop]
accounting_fragment = accounting_prefix + b"end FleetH2Construction\n\nend\n"
(HERE / "AccountingDefinitions.lean").write_bytes(accounting_fragment)
parts.append(accounting_fragment)
dependencies.append({**bind(accounting),
                     "transformation": "Exact prefix containing Test and the six concrete definitions, before the first private theorem; add only namespace/section closures.",
                     "extracted_fragment": bind(HERE / "AccountingDefinitions.lean")})
selections.append({"source": bind(accounting),
                   "source_lines_inclusive": [1, len(accounting_prefix.splitlines())],
                   "selected_original_prefix_sha256": hashlib.sha256(accounting_prefix).hexdigest(),
                   "selected_sha256": hashlib.sha256(accounting_fragment).hexdigest(),
                   "selected_bytes": len(accounting_fragment),
                   "transformation": "Exact definitions-only prefix; add only namespace/section closures. No theorem selected."})
parts.append(append.encode())
selections.append({"source": bind(HERE / "H2OptionalPool.append.lean"),
                   "source_lines_inclusive": [1, len(append.splitlines())],
                   "selected_sha256": hashlib.sha256(append.encode()).hexdigest(),
                   "selected_bytes": len(append.encode()), "transformation": "none; new append"})
(HERE / "H2OptionalPool.lean").write_bytes(b"\n\n".join(parts))
offset = 0
for i, selection in enumerate(selections):
    selection["output_byte_range_half_open"] = [offset, offset + len(parts[i])]
    offset += len(parts[i]) + (2 if i + 1 < len(parts) else 0)
assert offset == (HERE / "H2OptionalPool.lean").stat().st_size
standalone = [
    BASE / "fleet_w01_w05/h2-local-host-pool-continuation/H2LocalHostPool.lean",
    BASE / "fleet_w01_w05/h2-choice-lift-continuation/MatchingChoiceLift.lean",
    BASE / "fleet_control/continuation/h2_local_statistics/H2LocalPoolStatistics.lean",
    BASE / "fleet_w06_w10/continuation/matching_damage/MatchingPoolDamage.lean",
    BASE / "continuation/h2-test-budget/H2TestBudget.lean",
    BASE / "continuation/h2-history/HostHistory.lean",
    accounting,
]
(HERE / "ASSEMBLY.json").write_text(json.dumps({
    "status": "SOURCE_ASSEMBLY_ONLY_NOT_COMPILER_EVIDENCE",
    "join": "two newline bytes between successive selected components",
    "output": bind(HERE / "H2OptionalPool.lean"),
    "selections": selections,
    "full_standalone_references": [bind(p) for p in standalone],
    "proof_bytes_edited_in_selected_dependencies": False,
}, indent=2) + "\n")
(HERE / "DEPENDENCIES.json").write_text(json.dumps({
    "assembly": "Ordered exact components joined by two newline bytes; only the listed duplicate import removals and Test-definition extraction.",
    "dependencies": dependencies,
    "shared_omissions": "Parameters, token, and allowed-incidence proofs already occur in the local-host bundle; do not duplicate them from the statistics flat source.",
}, indent=2) + "\n")
manifest = {
    "status": "COMPLETE_PROOF_ATTEMPT_UNCOMPILED_SOURCE_REVIEW_PENDING",
    "repository": "tharunekam/open-math-agents",
    "public_theorems": 1, "private_transport_lemmas": 3,
    "expected_paired_axiom_reports": 2,
    "new_exact_H2_target_claim": False, "successful_schedule_assumed": False,
    "averages_assumed": False, "original_first_six_assumptions_retained": True,
    "original_Nat_card_weights": True, "original_Sigma_omitted_leaf_domain": True,
    "all_chronology_and_destination_eligibility_masks_retained": True,
    "only_extra_history_premise": "holdused: every old assignment belongs to that guest's supplied used set",
    "guard_expansion": "Exactly three increment occurrences and one allowance occurrence expanded, including chosenAt; source assumptions and Nat.card weight lets unchanged.",
    "current_revision_compiler_invocations": 0, "mathematical_tests_run": False,
    "remote_writes": False,
    "files": {name: bind(HERE / name) for name in [
        "H2OptionalPool.append.lean", "H2OptionalPool.lean", "H2OptionalPool.guard.lean",
        "declarations.json", "OPTIONAL_POOL_STATEMENT.txt", "DEPENDENCIES.json",
        "H2OptionalPool.private.lean", "H2OptionalPool.proof.lean", "TestDefinition.lean", "AccountingDefinitions.lean",
        "ASSEMBLY.json", "HANDOFF.md"
    ]},
    "API_seams_requiring_actual_compiler": [
        "Extensional generic-to-concrete row and weighted-column identity transport",
        "Actual-domain image-pool specialization and exact finite-sum transport",
        "Pointwise bounds and finite means from the uncompiled statistics family",
        "Literal expanded accounting guard and decision-instance normalization",
    ],
}
(HERE / "SOURCE_FREEZE.json").write_text(json.dumps(manifest, indent=2) + "\n")
print(json.dumps({key: manifest["files"][key] for key in [
    "H2OptionalPool.append.lean", "H2OptionalPool.lean", "H2OptionalPool.guard.lean", "declarations.json"
]}, indent=2))
print(json.dumps({"freeze": bind(HERE / "SOURCE_FREEZE.json")}, indent=2))
