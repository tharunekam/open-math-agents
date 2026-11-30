"""Adapter contract tests. These tests do not simulate or claim a Lean verdict."""
import copy
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

MODULE = Path(__file__).with_name("verify.py")
SPEC = importlib.util.spec_from_file_location("helper_verify", MODULE)
v = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(v)
TEST_ROOT = MODULE.resolve().parents[5]
SOURCE = b"import Mathlib\nnamespace Demo\ntheorem test (n : Nat) : n = n := rfl\nend Demo\n"
GUARD = b"theorem DemoGuard.test (n : Nat) : n = n := @_root_.Demo.test n\n"


def reference(path, raw, commit="1" * 40):
    return {"commit": commit, "path": "research/math-fleet/workers/w07/" + path,
            "git_blob": v.blob_id(raw), "sha256": v.digest(raw)}


def request():
    return {"schema_version": 1, "request_id": "adapter-test", "purpose": "kernel_helper",
            "source_repository": v.REPOSITORY, "helpers": [{"id": "test",
            "source": reference("Source.lean", SOURCE), "guard": reference("Guard.lean", GUARD, "2" * 40),
            "declarations": [{"name": "Demo.test", "guard_name": "DemoGuard.test"}]}]}


def serialized(data):
    return json.dumps(data).encode()


class SchemaTests(unittest.TestCase):
    def test_valid_distinct_source_and_guard_commits(self):
        self.assertEqual(v.validate_request(serialized(request())), request())

    def test_foreign_repository_and_nonhelper_purpose(self):
        for key, value in (("source_repository", "lefttosolve2/open-math-agents"),
                           ("source_repository", "evil/repo"), ("purpose", "proof_verification"),
                           ("schema_version", True)):
            with self.subTest(key=key, value=value):
                data = request(); data[key] = value
                with self.assertRaises(ValueError): v.validate_request(serialized(data))

    def test_unknown_commands_environment_and_flags(self):
        for key in ("command", "env", "hooks", "flags"):
            data = request(); data[key] = "false"
            with self.subTest(key=key), self.assertRaises(ValueError): v.validate_request(serialized(data))
        data = request(); data["helpers"][0]["command"] = "false"
        with self.assertRaises(ValueError): v.validate_request(serialized(data))

    def test_duplicate_json_keys(self):
        raw = serialized(request()).replace(b'"schema_version": 1', b'"schema_version": 1, "schema_version": 1')
        with self.assertRaisesRegex(ValueError, "duplicate JSON key"): v.validate_request(raw)

    def test_batch_bounds_and_duplicate_entries(self):
        for helpers in ([], request()["helpers"] * 5, request()["helpers"] * 2):
            data = request(); data["helpers"] = helpers
            with self.subTest(count=len(helpers)), self.assertRaises(ValueError): v.validate_request(serialized(data))

    def test_four_distinct_helpers_allowed(self):
        data = request()
        data["helpers"] = []
        for i in range(4):
            helper = copy.deepcopy(request()["helpers"][0]); helper["id"] = "helper-" + str(i)
            helper["guard"]["sha256"] = str(i + 3) * 64
            data["helpers"].append(helper)
        self.assertEqual(len(v.validate_request(serialized(data))["helpers"]), 4)

    def test_path_traversal_absolute_and_unicode(self):
        for path in ("/tmp/proof.lean", "research/math-fleet/workers/w07/../w10/A.lean",
                     "research/math-fleet/workers/w07//A.lean", "research/math-fleet/workers/w07/./A.lean",
                     "research/math-fleet/workers/w07/Α.lean", "proofs/A.lean",
                     "research/math-fleet/workers/w99/A.lean", "research/math-fleet/workers/w07/A.lean\n"):
            data = request(); data["helpers"][0]["source"]["path"] = path
            with self.subTest(path=path), self.assertRaises(ValueError): v.validate_request(serialized(data))

    def test_mutable_or_malformed_hashes(self):
        for key, value in (("commit", "main"), ("commit", "A" * 40), ("git_blob", "1" * 39), ("sha256", "z" * 64)):
            data = request(); data["helpers"][0]["source"][key] = value
            with self.subTest(key=key), self.assertRaises(ValueError): v.validate_request(serialized(data))

    def test_duplicate_or_injected_declarations(self):
        for value in ("Demo.test\n#print axioms X", "_root_.Demo.test", "DemoGuard.test", "Δ.test"):
            data = request(); data["helpers"][0]["declarations"][0]["name"] = value
            with self.subTest(value=value), self.assertRaises(ValueError): v.validate_request(serialized(data))

    def test_request_labels_do_not_change_semantic_key(self):
        data = request(); changed = copy.deepcopy(data)
        changed["request_id"] = "another-label"; changed["helpers"][0]["source"]["commit"] = "4" * 40
        self.assertEqual(v.verification_key(data), v.verification_key(changed))


class EventTests(unittest.TestCase):
    def fixture(self):
        env = {"GITHUB_EVENT_NAME": "push", "GITHUB_REPOSITORY": v.REPOSITORY,
               "GITHUB_REF": v.BRANCH, "GITHUB_SHA": "a" * 40}
        event = {"repository": {"full_name": v.REPOSITORY}, "ref": v.BRANCH,
                 "before": "b" * 40, "after": "a" * 40, "forced": False, "deleted": False}
        return env, event

    def test_exact_single_commit_push(self):
        env, event = self.fixture(); v.validate_event(event, env, "a" * 40, ["b" * 40])

    def test_event_repository_branch_commit_and_push_fences(self):
        for key, value in (("ref", "refs/heads/main"), ("after", "c" * 40), ("before", "c" * 40),
                           ("forced", True), ("deleted", True), ("repository", {"full_name": "evil/repo"})):
            env, event = self.fixture(); event[key] = value
            with self.subTest(key=key), self.assertRaises(ValueError): v.validate_event(event, env, "a" * 40, ["b" * 40])
        env, event = self.fixture()
        with self.assertRaises(ValueError): v.validate_event(event, env, "a" * 40, ["b" * 40, "c" * 40])
        env["GITHUB_EVENT_NAME"] = "pull_request"
        with self.assertRaises(ValueError): v.validate_event(event, env, "a" * 40, ["b" * 40])


class InputTests(unittest.TestCase):
    def test_regular_blob_exact_hash_and_byte_limit(self):
        ref = request()["helpers"][0]["source"]
        v.verify_blob(ref, SOURCE, "100644", ref["git_blob"], len(SOURCE))
        cases = [(SOURCE, "120000", ref["git_blob"], 9999), (SOURCE, "100755", ref["git_blob"], 9999),
                 (SOURCE + b"\n", "100644", ref["git_blob"], 9999),
                 (SOURCE, "100644", "f" * 40, 9999), (SOURCE, "100644", ref["git_blob"], 1)]
        for args in cases:
            with self.subTest(args=args[1:]), self.assertRaises(ValueError): v.verify_blob(ref, *args)
        wrong = dict(ref, sha256="0" * 64)
        with self.assertRaisesRegex(ValueError, "SHA256"): v.verify_blob(wrong, SOURCE, "100644", ref["git_blob"], 9999)

    def test_real_git_tree_path_and_symlink_validation(self):
        with tempfile.TemporaryDirectory(dir=TEST_ROOT) as folder:
            repo = Path(folder)
            def git(*args):
                return subprocess.check_output(["git", "-C", str(repo), *args], stderr=subprocess.PIPE)
            git("init", "-q")
            path = repo / request()["helpers"][0]["source"]["path"]
            path.parent.mkdir(parents=True); path.write_bytes(SOURCE)
            link = path.with_name("Link.lean"); link.symlink_to("Source.lean")
            git("add", ".")
            git("-c", "user.name=Adapter Test", "-c", "user.email=adapter@example.invalid", "commit", "-qm", "fixture")
            commit = git("rev-parse", "HEAD").decode().strip()
            ref = reference("Source.lean", SOURCE, commit)
            with patch.object(v, "SOURCE", repo):
                self.assertEqual(v.fetch_blob(ref, 9999), SOURCE)
                missing = dict(ref, path=ref["path"].replace("Source", "Missing"))
                with self.assertRaisesRegex(ValueError, "missing"): v.fetch_blob(missing, 9999)
                symlink = dict(ref, path=ref["path"].replace("Source", "Link"))
                with self.assertRaisesRegex(ValueError, "regular"): v.fetch_blob(symlink, 9999)

    def test_shortcuts_and_executable_source_are_refused(self):
        for token in ("sorry", "axiom", "native_decide", "unsafe", "run_cmd", "run_tac", "run_elab", "#eval", "#print"):
            raw = b"import Mathlib\n" + token.encode() + b"\n"
            with self.subTest(token=token), self.assertRaises(v.Rejected): v.check_source_policy(raw, "source")
        v.check_source_policy(b"/- # sorry /- axiom -/ -/\nimport Mathlib\n-- native_decide\n", "source")

    def test_unsupported_imports_and_guard_without_root_reference(self):
        with self.assertRaises(ValueError): v.check_source_policy(b"import Mathlib\nimport Lean\n", "source")
        with self.assertRaises(ValueError): v.check_source_policy(b"import Mathlib\n", "guard")
        with self.assertRaisesRegex(ValueError, "root-qualified"):
            v.assembled_bytes(request()["helpers"][0], SOURCE, GUARD.replace(b"@_root_.", b"@"))
        with self.assertRaisesRegex(ValueError, "root-qualified"):
            v.assembled_bytes(request()["helpers"][0], SOURCE, b'def message := "@_root_.Demo.test"\n')

    def test_exact_assembly_and_both_audits(self):
        assembled, audit = v.assembled_bytes(request()["helpers"][0], SOURCE, GUARD)
        self.assertEqual(assembled, SOURCE + b"\n\n" + GUARD + b"\n\n" + audit)
        self.assertEqual(audit, b"#print axioms _root_.Demo.test\n#print axioms _root_.DemoGuard.test\n")


class EvidenceTests(unittest.TestCase):
    names = ["Demo.test", "DemoGuard.test"]
    clean_log = "'Demo.test' depends on axioms: [propext,\n Classical.choice, Quot.sound]\n'DemoGuard.test' does not depend on any axioms\n"

    def test_complete_reports_with_allowed_axioms(self):
        result = v.parse_axioms(self.clean_log, self.names)
        self.assertEqual(result["Demo.test"]["axioms"], ["Classical.choice", "Quot.sound", "propext"])
        self.assertEqual(result["DemoGuard.test"]["axioms"], [])

    def test_lean_declaration_names_with_apostrophes(self):
        log = "'Demo.test'' does not depend on any axioms\n"
        self.assertEqual(v.parse_axioms(log, ["Demo.test'"])["Demo.test'"]["axioms"], [])

    def test_missing_duplicate_unexpected_and_partial_reports(self):
        logs = ["", "'Demo.test' does not depend on any axioms\n",
                self.clean_log + "'Demo.test' does not depend on any axioms\n",
                self.clean_log.replace("DemoGuard.test", "Other.test"),
                self.clean_log.replace("'DemoGuard.test'", "prefix 'DemoGuard.test'"),
                self.clean_log.replace("Quot.sound]", "Quot.sound")]
        for log in logs:
            with self.subTest(log=log), self.assertRaises(ValueError): v.parse_axioms(log, self.names)

    def test_sorry_and_extra_axioms_reject_the_actual_log(self):
        for axiom in ("sorryAx", "Lean.ofReduceBool", "userInventedAxiom"):
            with self.subTest(axiom=axiom), self.assertRaises(v.Rejected):
                v.parse_axioms(self.clean_log.replace("propext", axiom), self.names)

    def provenance_fixture(self):
        data = request(); raw = serialized(data)
        assembled, _ = v.assembled_bytes(data["helpers"][0], SOURCE, GUARD)
        entries = [v.input_entry(data["helpers"][0], assembled)]
        validation = {"request_sha256": v.digest(raw), "verification_key": v.verification_key(data)}
        provenance = {"purpose": "kernel_helper", "verification_key": v.verification_key(data),
                      "pins": v.PINS, "inputs": copy.deepcopy(entries)}
        return data, raw, validation, provenance, entries

    def test_exact_request_and_provenance_binding(self):
        _, raw, validation, provenance, entries = self.provenance_fixture()
        v.verify_provenance(raw, validation, provenance, entries)

    def test_changed_commit_metadata_cannot_reuse_a_semantic_key(self):
        data, _, validation, provenance, entries = self.provenance_fixture()
        data["helpers"][0]["source"]["commit"] = "5" * 40
        self.assertEqual(v.verification_key(data), validation["verification_key"])
        with self.assertRaisesRegex(ValueError, "request bytes changed"):
            v.verify_provenance(serialized(data), validation, provenance, entries)

    def test_missing_duplicate_or_changed_provenance_entries_fault(self):
        for mutation in ("missing", "duplicate", "commit", "declarations", "assembled"):
            _, raw, validation, provenance, entries = self.provenance_fixture()
            if mutation == "missing": provenance["inputs"] = []
            elif mutation == "duplicate": provenance["inputs"] *= 2
            elif mutation == "commit": provenance["inputs"][0]["guard"]["commit"] = "f" * 40
            elif mutation == "declarations": provenance["inputs"][0]["declarations"] = []
            else: provenance["inputs"][0]["assembled_sha256"] = "0" * 64
            with self.subTest(mutation=mutation), self.assertRaisesRegex(ValueError, "input provenance mismatch"):
                v.verify_provenance(raw, validation, provenance, entries)

    def evidence(self, folder, code=0, timed_out=False):
        directory = Path(folder) / "test"; directory.mkdir()
        item = request()["helpers"][0]
        assembled, audit = v.assembled_bytes(item, SOURCE, GUARD)
        for name, raw in (("source", SOURCE), ("guard", GUARD), ("assembled", assembled), ("audit", audit)):
            (directory / (name + ".lean")).write_bytes(raw)
        (directory / "compile.log").write_text(self.clean_log)
        invocation = {"argv": [str(Path(os.environ["ELAN_HOME"]) / "bin/lake"), "env", "lean", str(directory / "assembled.lean")],
                      "cwd": str(v.FC), "exit_code": code, "timed_out": timed_out, "timeout_seconds": v.COMPILE_TIMEOUT}
        v.write_json(directory / "invocation.json", invocation)
        return item, directory

    def test_assessment_distinguishes_rejection_shutdown_timeout_and_success(self):
        for code, timeout, expected in ((0, False, "kernel_checked"), (1, False, "rejected"),
                                       (143, False, "fault"), (-15, False, "fault"), (0, True, "fault")):
            with self.subTest(code=code, timeout=timeout), tempfile.TemporaryDirectory(dir=TEST_ROOT) as folder:
                with patch.dict(os.environ, {"ELAN_HOME": str(Path(folder) / "elan")}):
                    item, directory = self.evidence(folder, code, timeout)
                    self.assertEqual(v.assess_helper(item, directory)["status"], expected)

    def test_changed_assembly_guard_or_command_never_passes(self):
        for target in ("assembled.lean", "guard.lean", "audit.lean", "invocation.json"):
            with self.subTest(target=target), tempfile.TemporaryDirectory(dir=TEST_ROOT) as folder:
                with patch.dict(os.environ, {"ELAN_HOME": str(Path(folder) / "elan")}):
                    item, directory = self.evidence(folder)
                    path = directory / target
                    if target.endswith(".lean"):
                        path.write_bytes(path.read_bytes() + b"\n")
                    else:
                        record = v.read_json(path); record["argv"][-1] = "/different.lean"; v.write_json(path, record)
                    with self.assertRaises(ValueError): v.assess_helper(item, directory)


class DeploymentTests(unittest.TestCase):
    def test_compiler_pin_has_published_prior_runtime_evidence(self):
        evidence = v.read_json(MODULE.with_name("runtime-pin-evidence.json"))
        self.assertEqual(evidence["source_repository"], v.REPOSITORY)
        self.assertTrue(v.valid_hex(evidence["source_commit"], 40))
        runtime = evidence["recorded_runtime"]
        self.assertEqual(runtime["lean"], "4.33.1")
        self.assertEqual(runtime["lean_commit"], v.PINS["lean_commit"])
        self.assertEqual(runtime["mathlib_commit"], v.PINS["mathlib_commit"])
        self.assertEqual(runtime["formal_conjectures_host_commit"], v.PINS["formal_conjectures_commit"])

    def test_workflow_keeps_one_lane_read_only_and_cache_restore_only(self):
        workflow = (TEST_ROOT / v.WORKFLOW_PATH).read_text()
        self.assertIn("group: math-fleet-w02-verify", workflow)
        self.assertIn("runs-on: ubuntu-24.04", workflow)
        self.assertIn("contents: read", workflow)
        self.assertNotIn("contents: write", workflow)
        self.assertNotIn("actions/cache/save", workflow)
        self.assertNotIn("restore-keys:", workflow)
        self.assertNotIn("secrets.", workflow)
        self.assertNotIn("self-hosted", workflow)
        self.assertNotIn("repository: lefttosolve2", workflow)
        self.assertEqual(workflow.count("persist-credentials: false"), 2)


if __name__ == "__main__":
    unittest.main()
