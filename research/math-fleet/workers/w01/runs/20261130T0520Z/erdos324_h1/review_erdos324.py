#!/usr/bin/env python3
"""Recheck immutable source identities and the reviewed structural proof/adapter."""
import argparse
import ast
import difflib
import hashlib
import json
from pathlib import Path
import re


def identity(raw):
    return {
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
    }


def read_exact(path, sha):
    raw = Path(path).read_bytes()
    assert identity(raw)["sha256"] == sha, f"Reviewed input changed: {Path(path).name}"
    return raw.decode("utf-8"), identity(raw)


def write_json(path, data):
    Path(path).write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("proof", "reduction", "driver", "workflow", "baseline-driver",
                 "baseline-workflow", "frozen-verifier", "output-directory"):
        parser.add_argument("--" + name, required=True)
    args = parser.parse_args()
    proof, proof_id = read_exact(args.proof, "ac8eddae3dbe0885e0a71ffdb2909472d2433ed4b24a0434b7ea39a5b7aa4120")
    reduction, reduction_id = read_exact(args.reduction, "b729b13851d0941c18e59b70778d5c6889f889ad22cf2788bcf626bb7dcef6b0")
    driver, driver_id = read_exact(args.driver, "348f4ce107d58f09692839fa507b932d6f5c96c06504e3ecc73e349646b7f3dd")
    workflow, workflow_id = read_exact(args.workflow, "110c9a84accc3cefda48f87687e4019af6d782f08773e71d0574d8484af1dc60")
    baseline_driver, baseline_driver_id = read_exact(args.baseline_driver, "55d562abbb73ddd3b7417a89ecef2db7666df29e1af2364672aa61a7399fcd95")
    baseline_workflow, baseline_workflow_id = read_exact(args.baseline_workflow, "e3119014675a837ee31e703d8919968a3cbebaa0190fb14a7213469f122fb897")
    frozen, frozen_id = read_exact(args.frozen_verifier, "dc5fc0993d8c14ca58102f4202ea66a728d58436cc58730fa5a1b44be3d5772c")
    assert proof_id["git_blob"] == "e6b5e815b2f41e1cf294c809c8a3bbceef705031"
    assert reduction_id["git_blob"] == "aac08aa754dd07471d0c2d1df5c4bb150d768f55"
    assert frozen_id["git_blob"] == "8a703ca39450efd0b7bb4664e7f733bd28329b31"

    executable = re.sub(r"/-.*?-/", "", proof, flags=re.S)
    executable = re.sub(r"--[^\n]*", "", executable)
    imports = re.findall(r"^import (.+)$", executable, re.M)
    assert imports == ["OMAReductions.R_Erdos324_erdos_324_R1"]
    assert re.findall(r"^theorem (.+?) := by$", executable, re.M) == [
        "OMA.solution : OMA.R_Erdos324_erdos_324_R1.H1"]
    forbidden = [r"\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by)\b",
                 r"^\s*(?:#|set_option|macro|elab|attribute|instance|opaque)\b",
                 r"Erdos324\.erdos_324\b", r"\.H2\b", r"R_Erdos324_erdos_324_R1\.main\b"]
    assert not any(re.search(pattern, executable, re.M) for pattern in forbidden)
    fragments = {
        "coefficient_data_are_destructured_from_antecedent": "rintro ⟨d, c, hc⟩",
        "polynomial_uses_all_supplied_coefficients_at_positive_degrees": "∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i.1 + 1)",
        "evaluation_identity_preserves_integer_casts_and_all_naturals": "have heval (n : ℕ) :\n      f.eval (n : ℤ) = ∑ i : Fin d, c i * (n : ℤ) ^ (i.1 + 1)",
        "restricted_evaluation_simplification": "simp only [f, Polynomial.eval_finsetSum, Polynomial.eval_C_mul,\n      Polynomial.eval_X_pow]",
        "both_set_memberships_preserved": "change a₁ < b₁ at hab₁\n  change a₂ < b₂ at hab₂",
        "sum_equality_is_rewritten_by_the_proved_identity": "simp only [heval] at heq",
        "natural_order_totality_covers_both_orientations": "rcases le_total a₁ a₂ with hle | hle",
        "forward_hypothesis_arguments": "hc a₁ b₁ a₂ b₂ hab₁ hab₂ hle heq",
        "forward_coordinate_extensionality": "exact Prod.ext ha hb",
        "reverse_hypothesis_arguments_and_equality": "hc a₂ b₂ a₁ b₁ hab₂ hab₁ hle heq.symm",
        "reverse_both_coordinate_equalities": "exact Prod.ext ha.symm hb.symm",
    }
    for name, fragment in fragments.items():
        assert fragment in executable, name
    h1 = re.search(r"def H1 : Prop :=\n(.*?)(?=\n/--)", reduction, re.S).group(1).strip()
    h2 = re.search(r"def H2 : Prop :=\n(.*?)(?=\ntheorem main)", reduction, re.S).group(1).strip()
    antecedent, consequent = h1.split(") →\n  ∃ f :", 1)
    normalize = lambda value: re.sub(r"\s+", " ", value).strip()
    assert normalize(antecedent[1:]) == normalize(h2)
    assert consequent == " ℤ[X], {(a, b) : ℕ × ℕ | a < b}.InjOn fun (a, b) => f.eval (a : ℤ) + f.eval (b : ℤ)"

    proof_review = {
        "schema_version": 1,
        "reviewer": "Independent mathematical source reviewer",
        "verdict": "pass_mathematical_source_review",
        "target": "Erdos324.erdos_324.R1.H1",
        "proof": {"path": "proofs/Erdos324.erdos_324.R1.H1.lean", **proof_id},
        "reduction": {"path": "reductions/Erdos324.erdos_324.R1.lean", **reduction_id,
                      "independently_fetched_from": ["bd52a2fbaba43da1b990159816cfa1637ca36f15", "e191f84ed55c2358d609a1160837cbc1397e06bd"],
                      "repository": "tharunekam/open-math-agents", "identical_at_both_refs": True},
        "exact_h1_type": h1,
        "antecedent_exactly_matches_existing_h2_type": True,
        "exact_import": imports[0],
        "source_structure_checks": {name: True for name in fragments},
        "mathematical_review": {
            "evaluation": "Evaluation is a ring homomorphism: it takes each C(c_i) X^(i+1) to c_i n^(i+1) and distributes over the finite sum. All casts and exponents match the antecedent.",
            "forward_order": "For a1 <= a2, hc gives a1 = a2 and b1 = b2 directly; Prod.ext proves equality of the original pairs.",
            "reverse_order": "For a2 <= a1, exchange the entire pairs, keep each a < b membership, reverse the sum equality, and then reverse both coordinate conclusions.",
            "equal_first_coordinates": "Non-strict totality includes equality; either branch meets the supplied hypothesis. No order assumption on the second coordinates is introduced.",
            "zero_degree": "Fin 0 is empty, so the polynomial and coefficient sums are zero. The same evaluation and conditional argument apply. In fact such injectivity data cannot hold at d = 0, as pairs (0,1) and (0,2) have equal sums but unequal second coordinates; the proof does not construct or assume those data independently.",
            "zero_constant_term": "Every synthesized monomial has exponent i+1 >= 1, so the construction has zero constant term. No converse normalization theorem is needed for this implication.",
            "scope": "An unbounded conditional synthesis-and-symmetry bridge for all supplied d, c and all natural pairs. It neither constructs coefficient data nor proves H2 or the parent conjecture.",
        },
        "parent_placeholder_reference_in_executable_source": False,
        "proof_bypass_or_new_axiom_in_executable_source": False,
        "kernel_checked": False,
        "official_checked": False,
        "actual_axiom_report": None,
        "api_limit": "The three standard evaluation lemma names were reported checked by the author in current Mathlib documentation. Their exact declarations at the pinned Mathlib revision have not been independently fetched; actual pinned Lean elaboration remains required.",
        "required_runtime_guard": "example : _root_.OMA.R_Erdos324_erdos_324_R1.H1 := _root_.OMA.solution",
        "parent_closed": False,
        "remote_mutations": False,
    }

    substitutions = [
        ("oeis-a338686.R1.H1", "Erdos324.erdos_324.R1.H1"),
        ("oeis-a338686.R1.lean", "Erdos324.erdos_324.R1.lean"),
        ("54a2796d66575e4f0744bc6e41a3844321eb8850", "aac08aa754dd07471d0c2d1df5c4bb150d768f55"),
        ("OEIS A338686", "Erdős 324"),
        ("a338686", "erdos324"),
    ]
    transformed_driver, transformed_workflow = baseline_driver, baseline_workflow
    for old, new in substitutions:
        transformed_driver = transformed_driver.replace(old, new)
        transformed_workflow = transformed_workflow.replace(old, new)
    assert driver == transformed_driver
    assert workflow == transformed_workflow
    ast.parse(driver)
    frozen_ast = ast.parse(frozen)
    constants = {}
    for node in frozen_ast.body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            if node.targets[0].id in {"PINS", "CHECKER_HASHES", "ALLOWED_AXIOMS"}:
                constants[node.targets[0].id] = ast.literal_eval(node.value)
    assert constants["ALLOWED_AXIOMS"] == {"propext", "Classical.choice", "Quot.sound"}
    assert '"parent_path"' not in driver
    assert 'parent_path = "reductions/Erdos324.erdos_324.R1.lean"' in driver
    assert 'module.PINS["checker_repository"] = OWNER' in driver
    assert workflow.count("persist-credentials: false") == 3
    assert "permissions:\n  contents: read" in workflow
    assert "group: math-fleet-w01-a350012-verify\n  queue: max\n  cancel-in-progress: false" in workflow
    assert "secrets." not in workflow
    assert "pull_request_target" not in workflow
    assert "if: github.repository == 'tharunekam/open-math-agents'" in workflow
    action_pins = re.findall(r"uses: ([^\s]+)", workflow)
    assert all(re.fullmatch(r"actions/[a-z/-]+@[0-9a-f]{40}", pin) for pin in action_pins)

    adapter_review = {
        "schema_version": 1,
        "reviewer": "Independent verifier source reviewer",
        "verdict": "pass_static_adapter_review",
        "target": "Erdos324.erdos_324.R1.H1",
        "candidate_proof_sha256": proof_id["sha256"],
        "inputs": {"workflow": workflow_id, "driver": driver_id,
                   "comparison_workflow": baseline_workflow_id, "comparison_driver": baseline_driver_id,
                   "frozen_verifier": {"commit": "e7ef1b98250fda5d75b8dfbcb111e063e2d31bf8", **frozen_id},
                   "reduction": reduction_id},
        "exact_substitution_comparison": "Both files equal the previously reviewed A338686 wrappers after only target, displayed name, request label, path, and reduction-blob substitutions, including parent_path.",
        "substitutions": [{"old": old, "new": new} for old, new in substitutions],
        "unchanged_pins": constants["PINS"],
        "owner_repository_override": "tharunekam/open-math-agents",
        "unchanged_checker_hashes": constants["CHECKER_HASHES"],
        "allowed_axioms": sorted(constants["ALLOWED_AXIOMS"]),
        "reviewed_gates": [
            "Only the selected repository, w01 branch and push event are admitted; workflow has contents:read and pinned actions with persisted credentials disabled.",
            "Pushed source HEAD is checked against GITHUB_SHA; the immutable Git proof is bound through canonical path, regular-file mode, Git blob and SHA256.",
            "Exact parent reduction blob is checked at the frozen checker revision; official checker file hashes, clean state, catalog FC pin and build dependencies are unchanged.",
            "The original verifier is fetched from its immutable same-repository pin. The sole module override redirects checker_repository to the selected owner repository, with checker commit and hashes unchanged.",
            "Unmodified official lint and check.sh execute; full build/proof logs, invocation exits and compiled submission are retained.",
            "Accepted finalization requires checker/build/proof exit zero, unchanged source/checker bytes, the exact root-qualified statement guard and a single complete actual theorem axiom report limited to the existing allowed set.",
            "The adapter always writes validated status; the generic documentation-skip gate cannot be reached through normal adapter preparation.",
            "Trusted compiler/dependency cache is saved before executing submitted proof. Finalization, artifact upload, diagnostics and the acceptance gate remain present.",
        ],
        "concurrency": {"group": "math-fleet-w01-a350012-verify", "queue": "max", "cancel_in_progress": False,
                        "assessment": "Unchanged intentional shared serialization of w01 proof-verification jobs."},
        "runtime_acceptance_claimed": False,
        "evidence_limit": "Static source review only. The adapter binds whichever complete proof is pushed; later runtime evidence must be matched to this reviewed candidate hash. No compiler result or actual axiom list is established here.",
        "remote_mutations": False,
    }
    out = Path(args.output_directory)
    out.mkdir(parents=True, exist_ok=True)
    write_json(out / "REVIEW.json", proof_review)
    write_json(out / "VERIFIER_REVIEW.json", adapter_review)
    diff = "".join(difflib.unified_diff(baseline_driver.splitlines(keepends=True), driver.splitlines(keepends=True),
                                       fromfile="a338686/verify_a338686.py", tofile="erdos324/verify_erdos324.py"))
    diff += "".join(difflib.unified_diff(baseline_workflow.splitlines(keepends=True), workflow.splitlines(keepends=True),
                                        fromfile="a338686/workflow.yml", tofile="erdos324/workflow.yml"))
    (out / "WRAPPER_DIFF.patch").write_text(diff)
    print(json.dumps({"proof_review": identity((out / "REVIEW.json").read_bytes()),
                      "verifier_review": identity((out / "VERIFIER_REVIEW.json").read_bytes()),
                      "verdict": "pass_source_and_static_adapter_review", "kernel_checked": False}, indent=2))


if __name__ == "__main__":
    main()
