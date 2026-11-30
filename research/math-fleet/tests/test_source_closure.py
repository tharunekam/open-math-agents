#!/usr/bin/env python3
"""Independent adversarial tests for the offline source-composition auditor.

Synthetic Lean text exercises the conservative interface reader, not Lean
elaboration. The real six-source fixture is read without modification. No test
performs a network request or claims that this utility verifies kernel proofs.
"""
from __future__ import annotations

from copy import deepcopy
import hashlib
import importlib.util
import itertools
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest


HERE = Path(__file__).resolve().parent
UTILITY_CANDIDATES = (HERE / "source_closure.py", HERE.parent / "tools" / "source_closure.py")
UTILITY_PATH = next((p for p in UTILITY_CANDIDATES if p.is_file()), None)
if UTILITY_PATH is None:
    raise RuntimeError("source_closure.py is absent from the local or repository tools layout")
SPEC = importlib.util.spec_from_file_location("source_closure_under_review", UTILITY_PATH)
assert SPEC is not None and SPEC.loader is not None
SC = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(SC)

REAL_CANDIDATES = (
    HERE.parent / "proof-closure" / "erdos827" / "h2-composition",
    HERE.parent / "reviews" / "controller-20261130" / "erdos827" / "h2-composition",
)
REAL_PACKET = next((p for p in REAL_CANDIDATES if (p / "CLOSURE_INPUT.json").is_file()), None)

REPOSITORY = "tharunekam/open-math-agents"
COMMIT = "5f6ad4f06bff89441b747a758069a716ffaac40e"
TARGET = "Spec.example.R1.H1"


def independently_hash(raw):
    """Use Git's documented blob framing, independently of implementation helpers."""
    return {
        "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest(),
        "sha256": hashlib.sha256(raw).hexdigest(),
    }


def lean_namespace(reduction_id):
    return "OMA.R_" + re.sub(r"[^A-Za-z0-9]", "_", reduction_id)


def lean_target(target_id):
    reduction_id, child = target_id.rsplit(".", 1)
    return lean_namespace(reduction_id) + "." + child


def proof_text(target_id=TARGET):
    module = lean_namespace(target_id.rsplit(".", 1)[0]).removeprefix("OMA.")
    return f"import OMAReductions.{module}\n\ntheorem OMA.solution : {lean_target(target_id)} := by\n  trivial\n"


def reduction_text(parent=TARGET, number=1, count=2):
    reduction_id = parent + f".R{number}"
    ns = lean_namespace(reduction_id)
    module = lean_namespace(parent.rsplit(".", 1)[0]).removeprefix("OMA.")
    definitions = "".join(f"def H{i} : Prop := True\n" for i in range(1, count + 1))
    antecedents = " → ".join(f"H{i}" for i in range(1, count + 1))
    return (
        f"import OMAReductions.{module}\n\nnamespace {ns}\n"
        + definitions
        + f"theorem main : {antecedents} → {lean_target(parent)} := by\n  trivial\n"
        + f"end {ns}\n"
    )


class Packet:
    def __init__(self, base, target=TARGET):
        self.base = Path(base)
        self.base.mkdir(parents=True, exist_ok=True)
        self.manifest = {
            "schema_version": 1,
            "repository": REPOSITORY,
            "source_commit": COMMIT,
            "target_id": target,
            "files": [],
        }

    def add(self, repository_path, source, local_file=None):
        raw = source.encode("utf-8") if isinstance(source, str) else source
        local_file = local_file or f"source-{len(self.manifest['files'])}.lean"
        destination = self.base / local_file
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(raw)
        item = {"repository_path": repository_path, "local_file": local_file, **independently_hash(raw)}
        self.manifest["files"].append(item)
        return item

    def proof(self, target=TARGET, source=None):
        return self.add("proofs/" + target + ".lean", proof_text(target) if source is None else source)

    def reduction(self, parent=TARGET, number=1, count=2, source=None):
        reduction_id = parent + f".R{number}"
        return self.add("reductions/" + reduction_id + ".lean",
                        reduction_text(parent, number, count) if source is None else source)

    def audit(self):
        return SC.audit(self.manifest, self.base)


def edge(identifier, parent, children):
    return {"id": identifier, "target": parent, "children": list(children),
            "file": "reductions/" + identifier + ".lean"}


class CoreClosureTests(unittest.TestCase):
    def test_all_children_are_required(self):
        for count in (2, 3, 4):
            children = [f"child-{i}" for i in range(count)]
            rule = edge("parent.R1", "parent", children)
            for omitted in range(count):
                with self.subTest(count=count, omitted=omitted):
                    seeds = {c: c + ".lean" for i, c in enumerate(children) if i != omitted}
                    self.assertNotIn("parent", SC.compute_closure(seeds, [rule]))
            complete = SC.compute_closure({c: c + ".lean" for c in children}, [rule])
            self.assertEqual(complete["parent"]["children"], children)

    def test_one_complete_alternative_suffices(self):
        rules = [edge("parent.R1", "parent", ["a", "missing"]),
                 edge("parent.R2", "parent", ["a", "b"])]
        result = SC.compute_closure({"a": "a.lean", "b": "b.lean"}, rules)
        self.assertEqual(result["parent"]["reduction"], "parent.R2")

    def test_cycle_cannot_create_a_seed(self):
        rules = [edge("a.R1", "a", ["b"]), edge("b.R1", "b", ["a"]),
                 edge("self.R1", "self", ["self"])]
        self.assertEqual(SC.compute_closure({}, rules), {})
        self.assertNotIn("a", SC.compute_closure({"irrelevant": "q.lean"}, rules))

    def test_seed_breaks_cycle_without_circular_certificate(self):
        rules = [edge("a.R1", "a", ["b"]), edge("b.R1", "b", ["a"])]
        result = SC.compute_closure({"a": "a.lean"}, rules)
        self.assertEqual(result["a"]["kind"], "direct_source")
        self.assertEqual(result["b"]["children"], ["a"])
        self.assertLess(result["a"]["round"], result["b"]["round"])

    def test_empty_missing_children_do_not_create_axiom(self):
        self.assertNotIn("parent", SC.compute_closure({}, [edge("parent.R1", "parent", [])]))

    def test_transitive_certificate_has_strictly_earlier_children(self):
        rules = [edge("root.R1", "root", ["mid", "c"]),
                 edge("mid.R1", "mid", ["a", "b"])]
        result = SC.compute_closure({x: x + ".lean" for x in ("a", "b", "c")}, rules)
        self.assertEqual(result["root"]["round"], 2)
        for node in result.values():
            for child in node.get("children", []):
                self.assertLess(result[child]["round"], node["round"])

    def test_certificate_selection_is_input_order_independent(self):
        rules = [edge("root.R2", "root", ["a", "b"]),
                 edge("root.R1", "root", ["a", "b"]),
                 edge("mid.R1", "mid", ["root", "b"])]
        reference = SC.compute_closure({"a": "a.lean", "b": "b.lean"}, rules)
        for permutation in itertools.permutations(rules):
            actual = SC.compute_closure({"b": "b.lean", "a": "a.lean"}, list(permutation))
            self.assertEqual(actual, reference)
        self.assertEqual(reference["root"]["reduction"], "root.R1")

    def test_computation_does_not_mutate_inputs(self):
        seeds = {"a": "a.lean", "b": "b.lean"}
        rules = [edge("root.R1", "root", ["a", "b"])]
        before = deepcopy((seeds, rules))
        SC.compute_closure(seeds, rules)
        self.assertEqual((seeds, rules), before)


class PacketAuditTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix="source-closure-test-", dir=HERE)
        self.addCleanup(self.temporary.cleanup)
        self.area = Path(self.temporary.name)
        self.packet = Packet(self.area / "packet")

    def assert_invalid(self, packet=None):
        with self.assertRaises(SC.AuditError):
            (packet or self.packet).audit()

    def run_cli(self, manifest=None):
        manifest_file = self.packet.base / "manifest.json"
        manifest_file.write_text(json.dumps(self.packet.manifest if manifest is None else manifest), encoding="utf-8")
        process = subprocess.run([sys.executable, str(UTILITY_PATH), str(manifest_file)],
                                 cwd=self.packet.base, capture_output=True, text=True, check=False)
        self.assertEqual(process.stderr, "", process.stderr)
        return process.returncode, json.loads(process.stdout)

    def test_real_six_source_packet_closes_exact_h2(self):
        self.assertIsNotNone(REAL_PACKET, "the required real six-source fixture is missing")
        manifest = json.loads((REAL_PACKET / "CLOSURE_INPUT.json").read_text(encoding="utf-8"))
        report = SC.audit(manifest, REAL_PACKET)
        self.assertTrue(report["source_closure_established"])
        self.assertEqual(report["target_id"], "Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2")
        self.assertEqual(report["direct_source_count"], 4)
        self.assertEqual(report["reduction_source_count"], 2)
        self.assertEqual(len(report["certificate"]), 6)
        self.assertFalse(report["new_kernel_check_performed"])
        self.assertFalse(report["official_acceptance_claimed"])
        self.assertFalse(report["admission_authorized"])

    def test_omitting_any_real_leaf_does_not_establish_parent(self):
        self.assertIsNotNone(REAL_PACKET)
        original = json.loads((REAL_PACKET / "CLOSURE_INPUT.json").read_text(encoding="utf-8"))
        leaves = [f["repository_path"] for f in original["files"] if f["repository_path"].startswith("proofs/")]
        self.assertEqual(len(leaves), 4)
        for omitted in leaves:
            with self.subTest(omitted=omitted):
                manifest = deepcopy(original)
                manifest["files"] = [f for f in manifest["files"] if f["repository_path"] != omitted]
                report = SC.audit(manifest, REAL_PACKET)
                self.assertEqual(report["status"], "source_closure_not_established")
                self.assertFalse(report["source_closure_established"])
                self.assertIn(manifest["target_id"], report["unclosed_targets"])
                self.assertFalse(report["admission_authorized"])

    def test_changed_real_source_fails_original_hashes(self):
        self.assertIsNotNone(REAL_PACKET)
        manifest = json.loads((REAL_PACKET / "CLOSURE_INPUT.json").read_text(encoding="utf-8"))
        for item in manifest["files"]:
            (self.packet.base / item["local_file"]).write_bytes((REAL_PACKET / item["local_file"]).read_bytes())
        changed = self.packet.base / manifest["files"][0]["local_file"]
        changed.write_bytes(changed.read_bytes() + b"\n-- altered after observation\n")
        with self.assertRaises(SC.AuditError):
            SC.audit(manifest, self.packet.base)

    def test_literal_direct_source_is_positive_source_evidence_only(self):
        self.packet.proof()
        report = self.packet.audit()
        self.assertEqual(report["status"], "source_closure_established")
        self.assertFalse(report["new_kernel_check_performed"])
        self.assertFalse(report["official_acceptance_claimed"])
        self.assertFalse(report["admission_authorized"])
        self.assertTrue(any("manifest" in limit and "membership" in limit for limit in report["limits"]))

    def test_unrelated_proof_does_not_close_selected_target(self):
        self.packet.proof("Spec.other.R1.H1")
        report = self.packet.audit()
        self.assertEqual(report["status"], "source_closure_not_established")
        self.assertFalse(report["admission_authorized"])

    def test_complete_synthetic_and_or_reduction(self):
        self.packet.reduction(number=1)
        self.packet.reduction(number=2)
        self.packet.proof(TARGET + ".R1.H1")
        self.packet.proof(TARGET + ".R2.H1")
        self.packet.proof(TARGET + ".R2.H2")
        report = self.packet.audit()
        self.assertTrue(report["source_closure_established"])
        selected = next(c for c in report["certificate"] if c["target"] == TARGET)
        self.assertEqual(selected["reduction"], TARGET + ".R2")

    def test_nested_comments_and_escaped_string_decoys_are_ignored(self):
        decoys = (
            "/- theorem OMA.solution : Wrong := by trivial\n"
            " /- namespace Bogus\nend Bogus -/\n-/\n"
            "-- theorem OMA.solution : AlsoWrong := by trivial\n"
            'def note : String := "theorem OMA.solution : Decoy := by \\"sorry\\""\n'
        )
        self.packet.proof(source=decoys + proof_text())
        self.assertTrue(self.packet.audit()["source_closure_established"])

    def test_comment_only_declaration_cannot_be_a_proof(self):
        body = proof_text()
        self.packet.proof(source=body.splitlines()[0] + "\n/-\n" + body + "-/\n")
        self.assert_invalid()

    def test_string_only_declaration_cannot_be_a_proof(self):
        source = proof_text().splitlines()[0] + '\ndef note : String := "theorem OMA.solution : ' + lean_target(TARGET) + ' := by trivial"\n'
        self.packet.proof(source=source)
        self.assert_invalid()

    def test_string_token_in_actual_header_is_not_whitespace(self):
        for junk in ('"junk"', '"H2 → Hidden"'):
            with self.subTest(junk=junk):
                packet = Packet(self.area / ("header-" + str(len(junk))))
                source = proof_text().replace(lean_target(TARGET) + " :=", lean_target(TARGET) + " " + junk + " :=")
                packet.proof(source=source)
                self.assert_invalid(packet)

    def test_reduction_header_string_token_is_rejected(self):
        source = reduction_text().replace("H1 → H2 →", 'H1 "junk" → H2 →')
        self.packet.reduction(source=source)
        self.assert_invalid()

    def test_qualified_main_outside_namespace_cannot_use_local_hypothesis_names(self):
        ns = lean_namespace(TARGET + ".R1")
        source = reduction_text()
        source = source.replace("theorem main :", f"end {ns}\n\ndef H1 : Prop := False\ndef H2 : Prop := True\ntheorem {ns}.main :")
        source = source.rsplit("end " + ns, 1)[0]
        self.packet.reduction(source=source)
        self.assert_invalid()

    def test_whitespace_cannot_concatenate_identifier_and_number(self):
        self.packet.proof(source=proof_text().replace(".H1 :=", ".H 1 :="))
        self.assert_invalid()
        other = Packet(self.area / "split-hypotheses")
        other.reduction(source=reduction_text().replace("H1 → H2 →", "H 1 → H 2 →"))
        self.assert_invalid(other)

    def test_grammar_extensions_rejected_even_with_modifiers(self):
        commands = [
            'notation "H1" => False',
            'local notation "H1" => False',
            'scoped notation "H1" => False',
            'local infixr:25 " → " => And',
            'scoped prefix:100 "H1" => id',
            'local syntax "H1" : term',
            'scoped macro "H1" : term => `(False)',
            'local elab "H1" : term => pure (.sort .zero)',
        ]
        for index, command in enumerate(commands):
            with self.subTest(command=command):
                packet = Packet(self.area / f"grammar-{index}")
                packet.reduction(source=reduction_text().replace("theorem main :", command + "\ntheorem main :"))
                self.assert_invalid(packet)

    def test_wrong_namespace_cannot_supply_root_solution(self):
        self.packet.proof(source="namespace Wrong\n" + proof_text() + "end Wrong\n")
        self.assert_invalid()

    def test_attributed_declaration_cannot_hide_relative_target_shadow(self):
        target = "Demo.R1.H1"
        packet = Packet(self.area / "attributed-shadow", target=target)
        shadow = "@[simp] def OMA.R_Demo_R1.H1 : Prop := True\n"
        source = reduction_text(target).replace("theorem main :", shadow + "theorem main :")
        packet.reduction(parent=target, source=source)
        self.assert_invalid(packet)

    def test_quoted_identifier_cannot_hide_relative_target_shadow(self):
        target = "Demo.R1.H1"
        packet = Packet(self.area / "quoted-shadow", target=target)
        shadow = "def «OMA».R_Demo_R1.H1 : Prop := True\n"
        source = reduction_text(target).replace("theorem main :", shadow + "theorem main :")
        packet.reduction(parent=target, source=source)
        self.assert_invalid(packet)

    def test_root_qualified_name_does_not_erase_unsupported_lexical_context(self):
        source = proof_text().replace("theorem OMA.solution", "theorem _root_.OMA.solution")
        self.packet.proof(source="namespace Unrelated\n" + source + "end Unrelated\n")
        # This valid-looking name form lies outside the deliberately supported
        # root-lexical proof interface. Rejection is not a mathematical judgment.
        self.assert_invalid()

    def test_definition_lemma_and_private_declaration_do_not_replace_exact_theorem(self):
        for prefix in ("def", "lemma", "private theorem"):
            with self.subTest(prefix=prefix):
                packet = Packet(self.area / prefix.replace(" ", "-"))
                packet.proof(source=proof_text().replace("theorem OMA.solution", prefix + " OMA.solution"))
                self.assert_invalid(packet)

    def test_wrong_target_suffix_is_rejected_even_with_valid_hash(self):
        self.packet.proof(source=proof_text().replace(".H1 :=", ".H2 :="))
        self.assert_invalid()

    def test_duplicate_solution_declaration_is_ambiguous(self):
        self.packet.proof(source=proof_text() + proof_text())
        self.assert_invalid()

    def test_wrong_or_missing_reduction_hypothesis_is_rejected(self):
        original = reduction_text()
        changes = {
            "missing_definition": original.replace("def H2 : Prop := True\n", ""),
            "missing_premise": original.replace("H1 → H2 →", "H1 →"),
            "wrong_order": original.replace("H1 → H2 →", "H2 → H1 →"),
            "wrong_child": original.replace("def H2 : Prop", "def H3 : Prop").replace("H1 → H2 →", "H1 → H3 →"),
            "duplicate_definition": original.replace("def H2 : Prop := True", "def H2 : Prop := True\ndef H2 : Prop := True"),
            "implication_is_one_premise": original.replace("H1 → H2 →", "(H1 → H2) →"),
            "abbreviation_instead_of_definition": original.replace("def H2 : Prop", "abbrev H2 : Prop"),
            "parameterized_hypothesis": original.replace("def H1 : Prop", "def H1 (P : Prop) : Prop"),
        }
        for label, source in changes.items():
            with self.subTest(label=label):
                packet = Packet(self.area / label)
                packet.reduction(source=source)
                self.assert_invalid(packet)

    def test_ambient_variables_are_not_silently_dropped(self):
        self.packet.proof(source="variable {P : Prop}\n" + proof_text())
        self.assert_invalid()

    def test_closed_unrelated_namespace_variables_do_not_taint_later_theorem(self):
        prefix = "namespace Earlier\nvariable {P : Prop}\ndef value : Prop := P\nend Earlier\n"
        self.packet.proof(source=prefix + proof_text())
        self.assertTrue(self.packet.audit()["source_closure_established"])

    def test_unterminated_comments_strings_and_unbalanced_scopes_are_invalid(self):
        cases = [proof_text() + "/- unclosed", proof_text() + '\ndef note : String := "unclosed',
                 "namespace MissingEnd\n" + proof_text(), "end MissingStart\n" + proof_text()]
        for index, source in enumerate(cases):
            with self.subTest(index=index):
                packet = Packet(self.area / f"unbalanced-{index}")
                packet.proof(source=source)
                self.assert_invalid(packet)

    def test_forbidden_proof_escapes_are_rejected(self):
        for token in ("sorry", "admit", "native_decide"):
            with self.subTest(token=token):
                packet = Packet(self.area / token)
                packet.proof(source=proof_text().replace("trivial", token))
                self.assert_invalid(packet)
        packet = Packet(self.area / "axiom")
        packet.proof(source="axiom unsafeFact : False\n" + proof_text())
        self.assert_invalid(packet)

    def test_expected_import_must_be_code_not_comment(self):
        source = proof_text()
        self.packet.proof(source=source.replace("import OMAReductions.", "-- import OMAReductions."))
        self.assert_invalid()

    def test_stale_git_blob_and_sha256_each_fail_independently(self):
        for field in ("git_blob", "sha256"):
            with self.subTest(field=field):
                packet = Packet(self.area / field)
                item = packet.proof()
                item[field] = "0" * len(item[field])
                self.assert_invalid(packet)

    def test_unicode_byte_length_used_in_git_blob(self):
        item = self.packet.proof(source="-- π and → occupy multiple UTF-8 bytes\n" + proof_text())
        raw = (self.packet.base / item["local_file"]).read_bytes()
        wrong = hashlib.sha1(b"blob " + str(len(raw.decode("utf-8"))).encode() + b"\0" + raw).hexdigest()
        self.assertNotEqual(wrong, item["git_blob"])
        item["git_blob"] = wrong
        self.assert_invalid()

    def test_duplicate_file_records_are_rejected(self):
        item = self.packet.proof()
        self.packet.manifest["files"].append(dict(item))
        self.assert_invalid()

    def test_distinct_ids_colliding_after_sanitization_are_rejected(self):
        target = "Spec.alpha-beta.R1.H1"
        packet = Packet(self.area / "collision", target=target)
        packet.proof(target)
        packet.proof("Spec.alpha_beta.R1.H1")
        self.assert_invalid(packet)

    def test_unsafe_paths_are_rejected(self):
        values = ("../outside.lean", "/outside.lean", "nested/../../outside.lean", "nested\\outside.lean")
        for field in ("repository_path", "local_file"):
            for index, value in enumerate(values):
                with self.subTest(field=field, value=value):
                    packet = Packet(self.area / f"path-{field}-{index}")
                    packet.proof()[field] = value
                    self.assert_invalid(packet)

    def test_symlink_escape_is_rejected(self):
        item = self.packet.proof()
        local = self.packet.base / item["local_file"]
        outside = self.area / "outside.lean"
        outside.write_bytes(local.read_bytes())
        local.unlink()
        try:
            local.symlink_to(outside)
        except (OSError, NotImplementedError) as error:
            self.skipTest(str(error))
        self.assert_invalid()

    def test_missing_declared_file_is_not_a_proof(self):
        item = self.packet.proof()
        (self.packet.base / item["local_file"]).unlink()
        with self.assertRaises((SC.AuditError, OSError)):
            self.packet.audit()

    def test_invalid_utf8_is_not_lossily_decoded(self):
        self.packet.add("proofs/" + TARGET + ".lean", b"\xff\xfe")
        with self.assertRaises((SC.AuditError, UnicodeError)):
            self.packet.audit()

    def test_invalid_manifest_schema_and_required_fields(self):
        changes = [
            ("schema_version", None), ("schema_version", 2),
            ("schema_version", True), ("schema_version", 1.0),
            ("repository", "someone-else/open-math-agents"),
            ("source_commit", "main"), ("source_commit", "a" * 39),
            ("target_id", "Spec.root"), ("target_id", "Spec.root.R1.H5"),
            ("files", None), ("files", []), ("files", [None]),
        ]
        for index, (field, value) in enumerate(changes):
            with self.subTest(field=field, value=value):
                packet = Packet(self.area / f"schema-{index}")
                packet.proof()
                packet.manifest[field] = value
                self.assert_invalid(packet)

    def test_missing_hash_or_path_fields_are_invalid(self):
        for field in ("repository_path", "local_file", "git_blob", "sha256"):
            with self.subTest(field=field):
                packet = Packet(self.area / ("missing-" + field))
                del packet.proof()[field]
                self.assert_invalid(packet)

    def test_cli_exit_zero_is_source_only(self):
        self.packet.proof()
        code, report = self.run_cli()
        self.assertEqual(code, 0)
        self.assertTrue(report["source_closure_established"])
        self.assertFalse(report["new_kernel_check_performed"])
        self.assertFalse(report["official_acceptance_claimed"])

    def test_cli_missing_input_has_structured_invalid_verdict(self):
        item = self.packet.proof()
        (self.packet.base / item["local_file"]).unlink()
        code, report = self.run_cli()
        self.assertEqual(code, 2)
        self.assertEqual(report["status"], "invalid_input")
        self.assertFalse(report["source_closure_established"])
        self.assertFalse(report["admission_authorized"])

    def test_cli_nul_path_has_structured_invalid_verdict(self):
        self.packet.proof()["local_file"] = "bad\0name.lean"
        code, report = self.run_cli()
        self.assertEqual(code, 2)
        self.assertEqual(report["status"], "invalid_input")
        self.assertFalse(report["source_closure_established"])

    def test_cli_not_established_never_authorizes_admission(self):
        self.packet.proof("Spec.other.R1.H1")
        code, report = self.run_cli()
        self.assertEqual(code, 3)
        self.assertEqual(report["status"], "source_closure_not_established")
        self.assertFalse(report["source_closure_established"])
        self.assertFalse(report["admission_authorized"])


if __name__ == "__main__":
    unittest.main()
