import copy
import importlib.util
import json
import pathlib
import unittest

SOURCE = pathlib.Path(__file__).parents[1] / "tools" / "coordination.py"
SPEC = importlib.util.spec_from_file_location("coordination", SOURCE)
c = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(c)
BLOB, HEAD = "b" * 40, "c" * 40
T0 = "2026-11-29T22:00:00Z"
TARGET = "Example.result.R1.H2"
OWNER = c.shard(TARGET)


def action(state, op, now=T0, worker=OWNER, **extra):
    lease = state["workers"][worker]["lease"]
    base = {"op": op, "worker": worker, "now": now}
    if lease:
        base.update(run_id=lease["run_id"], worker_generation=lease["worker_generation"])
        if lease["target"]:
            base.update(target=lease["target"], target_generation=state["targets"][lease["target"]]["generation"])
    base.update(extra)
    return base


def step(state, op, **kw):
    return c.transition(state, action(state, op, **kw))[0]


def acquired():
    state = c.initial_state(T0, ready=True)
    return step(state, "acquire", run_id="run-a", target=TARGET)


def evidence(kind="exact_target_proof"):
    return {"artifact": {"kind": kind, "target_id": TARGET, "path": f"proofs/{TARGET}.lean",
                         "proof_sha256": "d" * 64, "head_sha": "e" * 40},
            "kernel": {"proof_sha256": "d" * 64, "exit_code": 0, "statement_guard": True,
                       "sorry_ax": False, "axioms": ["propext", "Classical.choice", "Quot.sound"], "report_ref": "kernel.json"},
            "official_local": {"proof_sha256": "d" * 64, "head_sha": "e" * 40,
                               "verdict": "accepted", "checker_revision": "f" * 40, "report_ref": "official.json"},
            "independent_review": {"verdict": "pass", "proof_sha256": "d" * 64,
                                   "reviewer_id": "independent-agent", "report_ref": "review.json"}}


def submission():
    return {"pr_url": "https://github.com/lefttosolve2/open-math-agents/pull/123",
            "head_sha": "e" * 40, "proof_sha256": "d" * 64, "path": f"proofs/{TARGET}.lean"}


def published():
    state = step(acquired(), "record", stage="official_checked", evidence=evidence())
    state = step(state, "authorize_publish", publish_nonce="unique-nonce-123456")
    return step(state, "record", stage="submitted", publish_nonce="unique-nonce-123456", evidence={"submission": submission()})


class CoordinationTests(unittest.TestCase):
    def test_readiness_gate(self):
        s = c.initial_state(T0)
        unchanged, out = c.transition(s, action(s, "acquire", run_id="timer"))
        self.assertEqual(unchanged, s)
        self.assertEqual(out["outcome"], "deployment_not_ready")
        s = step(s, "activate", worker="w01", manifest_sha256="a" * 64)
        self.assertTrue(s["deployment"]["ready"])

    def test_manual_and_timer_overlap(self):
        s = acquired()
        duplicate, out = c.transition(s, action(s, "acquire", run_id="other-timer"))
        self.assertEqual(s, duplicate)
        self.assertEqual(out["outcome"], "busy")

    def test_failed_atomic_claim_does_not_consume_worker(self):
        s = c.initial_state(T0, ready=True)
        other = next(w for w in c.WORKERS if w != OWNER)
        with self.assertRaises(c.CoordinationError):
            step(s, "acquire", worker=other, run_id="wrong-shard", target=TARGET)
        self.assertEqual(s["revision"], 0)
        self.assertIsNone(s["workers"][other]["lease"])

    def test_two_proposals_from_same_snapshot_only_one_cas(self):
        s = c.initial_state(T0, ready=True)
        p = c.plan(s, action(s, "acquire", run_id="run1", target=TARGET), BLOB, HEAD)
        q = c.plan(s, action(s, "acquire", run_id="run2", target=TARGET), BLOB, HEAD)
        c.verify_proposal(p, s, BLOB, HEAD)
        with self.assertRaises(c.CoordinationError):
            c.verify_proposal(q, p["proposed_state"], p["confirmation"]["control_blob_sha"], "9" * 40)

    def test_branch_change_even_unchanged_control_rejects(self):
        s = acquired()
        p = c.plan(s, action(s, "heartbeat"), BLOB, HEAD)
        with self.assertRaises(c.CoordinationError):
            c.verify_proposal(p, s, BLOB, "9" * 40)

    def test_stale_generation_cannot_heartbeat_release_or_publish(self):
        s = acquired()
        old = action(s, "heartbeat", now="2026-11-29T23:31:00Z")
        s = step(s, "acquire", now="2026-11-29T23:31:00Z", run_id="recovery", target=TARGET)
        self.assertEqual(s["workers"][OWNER]["generation"], 2)
        for op in ("heartbeat", "release_target", "finish", "authorize_publish"):
            with self.assertRaises(c.CoordinationError):
                c.transition(s, {**old, "op": op, "reason": "old owner", "publish_nonce": "unique-old-123456"})

    def test_expired_owner_recovery_does_not_clear_new_owner_target(self):
        s = acquired()
        new = next(w for w in c.WORKERS if w != OWNER)
        s["assignments"][TARGET] = new  # Represents a prior CAS-approved inactive reassignment.
        s = step(s, "acquire", now="2026-11-29T23:31:00Z", worker=new, run_id="new", target=TARGET)
        s = step(s, "acquire", now="2026-11-29T23:32:00Z", run_id="old-worker-new-run", target=None)
        self.assertEqual(s["targets"][TARGET]["lease"]["worker"], new)

    def test_long_session_renewals_and_exact_expiry(self):
        s = acquired()
        for hour in range(23, 28):
            stamp = f"2026-11-{29 if hour < 24 else 30}T{hour % 24:02d}:00:00Z"
            s = step(s, "heartbeat", now=stamp)
        expiry = s["workers"][OWNER]["lease"]["expires_at"]
        with self.assertRaises(c.CoordinationError):
            step(s, "heartbeat", now=expiry)

    def test_helper_or_rejected_checker_cannot_authorize_publication(self):
        s = acquired()
        with self.assertRaises(c.CoordinationError):
            step(s, "record", stage="official_checked", evidence=evidence("helper"))
        ev = evidence()
        ev["official_local"]["verdict"] = "rejected"
        with self.assertRaises(c.CoordinationError):
            step(s, "record", stage="official_checked", evidence=ev)

    def test_unresolved_intent_survives_expiry_and_requires_reconciliation(self):
        s = step(acquired(), "record", stage="official_checked", evidence=evidence())
        s = step(s, "authorize_publish", publish_nonce="unique-nonce-123456")
        s = step(s, "acquire", now="2026-11-29T23:31:00Z", run_id="recovery", target=TARGET)
        with self.assertRaises(c.CoordinationError):
            step(s, "authorize_publish", now="2026-11-29T23:31:00Z", publish_nonce="different-nonce-123")
        s = step(s, "reconcile_publish", now="2026-11-29T23:31:00Z", lookup={
            "complete": True, "branch": c.publication_branch(TARGET), "checked_at": "2026-11-29T23:31:00Z",
            "source_urls": ["https://github.com/lefttosolve2/open-math-agents/pull/123"], "submission": submission()})
        self.assertEqual(s["targets"][TARGET]["record"]["stage"], "submitted")

    def test_acceptance_requires_matching_ci_head_bytes_and_merge(self):
        s = published()
        ci = {"conclusion": "success", "proof_sha256": "d" * 64, "head_sha": "e" * 40,
              "run_url": "https://github.com/lefttosolve2/open-math-agents/actions/runs/456"}
        merge = {**submission(), "merged": True, "merge_commit_sha": "1" * 40}
        for altered in ({**ci, "head_sha": "1" * 40}, {**ci, "proof_sha256": "2" * 64}):
            with self.assertRaises(c.CoordinationError):
                step(s, "observe_acceptance", observed_target=TARGET, official_ci=altered, merge=merge)
        with self.assertRaises(c.CoordinationError):
            step(s, "observe_acceptance", observed_target=TARGET, official_ci=ci, merge={**merge, "merged": False})
        accepted = step(s, "observe_acceptance", observed_target=TARGET, official_ci=ci, merge=merge)
        self.assertEqual(accepted["targets"][TARGET]["record"]["stage"], "accepted")
        self.assertEqual(accepted["targets"][TARGET]["record"]["scope"], "intermediate_step")

    def test_proposal_tampering_rejected(self):
        s = acquired()
        p = c.plan(s, action(s, "heartbeat"), BLOB, HEAD)
        p["proposed_state"]["revision"] += 1
        with self.assertRaises(c.CoordinationError):
            c.verify_proposal(p, s, BLOB, HEAD)

    def test_pending_record_cannot_be_erased_and_repairs_preserve_history(self):
        s = published()
        with self.assertRaises(c.CoordinationError):
            step(s, "record", stage="research", evidence={})
        repaired = step(s, "record", stage="kernel_checked", evidence=evidence(),
                        repair_pr_url=submission()["pr_url"], expected_submitted_head="e" * 40)
        self.assertEqual(repaired["targets"][TARGET]["submission_history"][0]["stage"], "submitted")
        self.assertEqual(repaired["targets"][TARGET]["repair_pr_url"], submission()["pr_url"])

    def test_pending_target_is_not_new_research(self):
        s = step(published(), "finish", reason="submitted")
        with self.assertRaises(c.CoordinationError):
            step(s, "acquire", run_id="new-research", target=TARGET)
        s = step(s, "acquire", run_id="tracker", target=TARGET, purpose="track")
        self.assertEqual(s["targets"][TARGET]["record"]["stage"], "submitted")

    def test_repair_reconciliation_cannot_switch_pr(self):
        s = step(published(), "record", stage="official_checked", evidence=evidence(),
                 repair_pr_url=submission()["pr_url"], expected_submitted_head="e" * 40)
        s = step(s, "authorize_publish", publish_nonce="repair-nonce-123456")
        self.assertEqual(s["targets"][TARGET]["publish_intent"]["repair_pr_url"], submission()["pr_url"])
        wrong = {**submission(), "pr_url": "https://github.com/lefttosolve2/open-math-agents/pull/999"}
        with self.assertRaises(c.CoordinationError):
            step(s, "reconcile_publish", lookup={"complete": True, "branch": c.publication_branch(TARGET),
                 "checked_at": T0, "source_urls": [wrong["pr_url"]], "submission": wrong})

    def test_different_targets_and_workers_do_not_share_long_work_lock(self):
        s = acquired()
        second = next(f"Other{i}" for i in range(100) if c.shard(f"Other{i}") != OWNER)
        w = c.shard(second)
        s = step(s, "acquire", worker=w, run_id="other", target=second)
        self.assertEqual(sum(bool(x["lease"]) for x in s["workers"].values()), 2)


if __name__ == "__main__":
    unittest.main()
