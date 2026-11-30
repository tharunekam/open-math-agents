"""Offline boundary/integration tests; no Lean process, download, or shared runtime writes."""
import copy
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

BASE = Path(__file__).resolve().parents[1]
ADAPTER = BASE / "research/math-fleet/verifier"
H2 = BASE.parents[1] / "proof-work/review-h2-20261130"
spec = importlib.util.spec_from_file_location("verifier", ADAPTER / "verify.py")
v = importlib.util.module_from_spec(spec)
spec.loader.exec_module(v)
REQUEST = json.loads((ADAPTER / "request.json").read_text())


class InputBoundaries(unittest.TestCase):
    def test_exact_initial_request_and_real_source(self):
        self.assertEqual(v.validate_request(json.dumps(REQUEST)), REQUEST)
        proof = (H2 / REQUEST["proof_path"]).read_bytes()
        v.verify_source_bytes(REQUEST, proof)
        with self.assertRaisesRegex(ValueError, "SHA256"):
            v.verify_source_bytes(REQUEST, proof + b"\n")
        with self.assertRaisesRegex(ValueError, "regular"):
            v.verify_source_bytes(REQUEST, proof, mode="120000")
        with self.assertRaisesRegex(ValueError, "Git tree"):
            v.verify_source_bytes(REQUEST, proof, actual_blob="0" * 40)

    def test_request_rejects_unsafe_or_inexact_inputs(self):
        cases = [
            ("proof_path", "../tools/check.sh"), ("proof_path", "proofs/x/../../tools/check.sh"),
            ("proof_path", REQUEST["proof_path"] + "\nfile=evil"), ("target_id", "../outside"),
            ("source_repository", "attacker/unrelated"), ("source_commit", "main"),
            ("proof_sha256", "A" * 64), ("proof_git_blob", "not-a-hash"),
            ("checker_commit", "0" * 40), ("formal_conjectures_commit", "0" * 40),
            ("mathlib_commit", "0" * 40), ("lean_toolchain", "leanprover/lean4:nightly"),
            ("schema_version", True), ("command", "echo should-not-execute"),
        ]
        for key, value in cases:
            with self.subTest(key=key, value=value):
                bad = copy.deepcopy(REQUEST)
                bad[key] = value
                with self.assertRaises(ValueError):
                    v.validate_request(json.dumps(bad))
        raw = json.dumps(REQUEST)[:-1] + ', "source_commit": "' + "0" * 40 + '"}'
        with self.assertRaisesRegex(ValueError, "duplicate"):
            v.validate_request(raw)

    def test_actual_accepted_h2_guard_and_axioms_match_independent_binding(self):
        lint = json.loads((H2 / "lint.json").read_text())
        actual = (H2 / "official-guarded-submission.lean").read_bytes()
        expected, guard = v.expected_submission(lint, (H2 / REQUEST["proof_path"]).read_bytes())
        self.assertEqual(expected, actual)
        self.assertEqual(v.digest(actual), "1596a9b81183cbde2ed53edc9de1d6b9852102aa80b8ee326efcd3ff38feef65")
        self.assertIn("_root_.OMA.R_Hilbert5", guard)
        axioms, _ = v.axioms_from_log((H2 / "official-lean.full.log").read_text(), "OMA.solution")
        self.assertEqual(set(axioms), v.ALLOWED_AXIOMS)
        with self.assertRaisesRegex(ValueError, "forbidden"):
            v.axioms_from_log("'OMA.solution' depends on axioms: [propext, sorryAx]", "OMA.solution")
        with self.assertRaisesRegex(ValueError, "no theorem"):
            v.axioms_from_log("'Different.solution' depends on axioms: [propext]", "OMA.solution")
        with self.assertRaisesRegex(ValueError, "multiple or conflicting"):
            v.axioms_from_log("'OMA.solution' does not depend on any axioms\n"
                              "'OMA.solution' depends on axioms: [sorryAx]\n", "OMA.solution")
        with self.assertRaisesRegex(ValueError, "complete output line"):
            v.axioms_from_log("a diagnostic quoting 'OMA.solution' depends on axioms: [propext]\n", "OMA.solution")

    def test_pinned_official_sources_are_exact(self):
        for path, expected in v.CHECKER_HASHES.items():
            self.assertEqual(v.digest((BASE / "reference" / Path(path).name).read_bytes()), expected)


class LocalIntegration(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="offline-", dir=BASE / "tests")
        self.root = Path(self.temp.name)
        self.control = self.root / "control"
        self.control.mkdir()
        self.command("git", "init", "-q", str(self.control))
        (self.control / "README").write_text("initial fixture\n")
        self.commit()
        self.initial = self.head()
        target = self.control / v.REQUEST_PATH
        target.parent.mkdir(parents=True)
        target.write_text(json.dumps(REQUEST))
        self.commit()
        self.env = dict(os.environ, GITHUB_WORKSPACE=str(self.root), GITHUB_SHA=self.head(),
                        GITHUB_REF="refs/heads/research/math-fleet/w10", GITHUB_EVENT_PATH=str(self.root / "event.json"),
                        GITHUB_OUTPUT=str(self.root / "outputs"), GITHUB_STEP_SUMMARY=str(self.root / "summary"))
        self.event(self.initial)

    def tearDown(self):
        self.temp.cleanup()

    def command(self, *args):
        return subprocess.check_output(args, stderr=subprocess.STDOUT)

    def head(self):
        return self.command("git", "-C", str(self.control), "rev-parse", "HEAD").decode().strip()

    def commit(self):
        self.command("git", "-C", str(self.control), "add", ".")
        self.command("git", "-C", str(self.control), "-c", "user.name=Offline Fixture",
                     "-c", "user.email=fixture@example.invalid", "commit", "-qm", "offline fixture")

    def event(self, before):
        self.env["GITHUB_SHA"] = self.head()
        (self.root / "event.json").write_text(json.dumps({"before": before, "after": self.head(), "forced": False}))

    def run_adapter(self, command):
        return subprocess.run([sys.executable, "-I", str(ADAPTER / "verify.py"), command],
                              env=self.env, capture_output=True, text=True)

    def test_new_request_runs_and_documentation_only_is_explicitly_skipped(self):
        self.assertEqual(self.run_adapter("validate").returncode, 0)
        self.assertIn("run=1", (self.root / "outputs").read_text())
        before = self.head()
        (self.control / "research/math-fleet/verifier/README.md").write_text("documentation only\n")
        self.commit()
        self.event(before)
        self.assertEqual(self.run_adapter("validate").returncode, 0)
        self.assertEqual(self.run_adapter("finalize").returncode, 0)
        result = json.loads((self.root / "evidence/result.json").read_text())
        self.assertEqual(result["status"], "skipped_documentation_change")
        self.assertNotIn("official_checker_verdict", result)
        self.assertFalse(result["new_mathematical_result_claimed"])

    def test_verifier_fix_and_explicit_retry_are_not_silently_skipped(self):
        before = self.head()
        (self.control / "research/math-fleet/verifier/verify.py").write_text("# reviewed verifier fix\n")
        self.commit()
        self.event(before)
        self.assertEqual(self.run_adapter("validate").returncode, 0)
        self.assertIn("run=1", (self.root / "outputs").read_text())
        before = self.head()
        retry = dict(REQUEST, request_id="ci-validation-retry-after-observed-fault")
        (self.control / v.REQUEST_PATH).write_text(json.dumps(retry))
        self.commit()
        self.event(before)
        self.assertEqual(self.run_adapter("validate").returncode, 0)
        validation = json.loads((self.root / "evidence/validation.json").read_text())
        self.assertEqual(validation["status"], "validated")

    def test_multi_commit_push_is_rejected_before_any_proof_fetch(self):
        (self.control / "README").write_text("second commit in same push\n")
        self.commit()
        self.event(self.initial)
        self.assertNotEqual(self.run_adapter("validate").returncode, 0)
        self.assertIn("exactly one new commit", (self.root / "evidence/adapter-error.json").read_text())
        self.assertFalse((self.root / "source").exists())
        self.assertFalse((self.root / ".elan").exists())

    def test_missing_verdict_is_fault_and_gate_fails(self):
        self.assertEqual(self.run_adapter("validate").returncode, 0)
        self.assertEqual(self.run_adapter("finalize").returncode, 0)
        self.assertEqual(json.loads((self.root / "evidence/result.json").read_text())["status"], "fault")
        self.assertEqual(self.run_adapter("gate").returncode, 1)

    def test_accepted_label_without_completed_evidence_is_not_success(self):
        self.assertEqual(self.run_adapter("validate").returncode, 0)
        out = self.root / "evidence"
        (out / "verdict.json").write_text(json.dumps({"verdict": "accepted", "reason": "fixture"}))
        (out / "checker-exit.json").write_text(json.dumps({"exit_code": 0}))
        self.assertEqual(self.run_adapter("finalize").returncode, 0)
        self.assertEqual(json.loads((out / "result.json").read_text())["status"], "fault")
        self.assertEqual(self.run_adapter("gate").returncode, 1)

    def test_logging_wrapper_preserves_large_binary_output_arguments_and_failure(self):
        fake = self.root / "actual-lake"
        fake.write_text("#!/usr/bin/env python3\nimport json,sys\nfrom pathlib import Path\n"
                        "Path('actual-args.json').write_text(json.dumps(sys.argv[1:]))\n"
                        "sys.stdout.buffer.write(b'x'*17000+b'\\xff\\n');sys.stdout.buffer.flush()\n"
                        "sys.stderr.buffer.write(b'actual stderr\\n');sys.stderr.buffer.flush()\n"
                        "sys.exit(7)\n")
        fake.chmod(0o755)
        out = self.root / "evidence"
        out.mkdir()
        env = dict(self.env, FLEET_REAL_LAKE=str(fake), FLEET_EVIDENCE=str(out), LEAN_NUM_THREADS="1")
        args = ["build", "Target.with a space'and-quote"]
        run = subprocess.run([sys.executable, "-I", str(ADAPTER / "lake-log.py"), *args],
                             cwd=self.root, env=env, capture_output=True)
        self.assertEqual(run.returncode, 7)
        expected = b"x" * 17000 + b"\xff\nactual stderr\n"
        self.assertEqual(run.stdout, expected)
        self.assertEqual((out / "build.log").read_bytes(), expected)
        self.assertEqual(json.loads((self.root / "actual-args.json").read_text()), args)
        self.assertEqual(json.loads((out / "build-invocation.json").read_text())["exit_code"], 7)

    def test_guarded_source_is_copied_before_child_runs(self):
        fake = self.root / "actual-lake"
        fake.write_text("#!/usr/bin/env python3\nimport sys\nfrom pathlib import Path\nPath(sys.argv[-1]).unlink()\n")
        fake.chmod(0o755)
        out = self.root / "evidence"
        out.mkdir()
        source = self.root / "OMASubmission_123.lean"
        exact = b"-- offline fixture, not a proof\n"
        source.write_bytes(exact)
        env = dict(self.env, FLEET_REAL_LAKE=str(fake), FLEET_EVIDENCE=str(out))
        run = subprocess.run([sys.executable, "-I", str(ADAPTER / "lake-log.py"), "env", "lean", source.name],
                             cwd=self.root, env=env, capture_output=True)
        self.assertEqual(run.returncode, 0)
        self.assertFalse(source.exists())
        self.assertEqual((out / "compiled-submission.lean").read_bytes(), exact)


class WorkflowStructure(unittest.TestCase):
    def test_read_only_pinned_serial_workflow(self):
        import yaml
        workflow = BASE / ".github/workflows/math-fleet-verify.yml"
        raw = workflow.read_text()
        d = yaml.load(raw, Loader=yaml.BaseLoader)
        self.assertEqual(set(d["on"]), {"push"})
        self.assertEqual(d["on"]["push"]["branches"], ["research/math-fleet/w10"])
        self.assertEqual(d["on"]["push"]["paths"], [".github/workflows/math-fleet-verify.yml", "research/math-fleet/verifier/**"])
        self.assertEqual(d["permissions"], {"contents": "read"})
        self.assertEqual(d["concurrency"], {"group": "math-fleet-verify", "queue": "max", "cancel-in-progress": "false"})
        self.assertEqual(len(d["jobs"]), 1)
        self.assertNotIn("secrets.", raw)
        steps = d["jobs"]["verify"]["steps"]
        for step in steps:
            if "uses" in step:
                self.assertRegex(step["uses"], r"@([0-9a-f]{40})$")
            if step.get("uses", "").startswith("actions/checkout@"):
                self.assertEqual(step["with"]["persist-credentials"], "false")
        cache_save = next(i for i,s in enumerate(steps) if s.get("uses", "").startswith("actions/cache/save@"))
        official_check = next(i for i,s in enumerate(steps) if s.get("run", "").endswith("verify.py check"))
        self.assertLess(cache_save, official_check)


if __name__ == "__main__":
    unittest.main(verbosity=2)
