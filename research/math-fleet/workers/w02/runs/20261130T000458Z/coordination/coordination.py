#!/usr/bin/env python3
"""Offline, cooperative coordination planner. It never performs a remote mutation.

Every proposal needs a GitHub branch-head compare-and-swap and readback before use.
Evidence is checked for consistency, not independently fetched or authenticated.
GitHub cannot atomically enforce these application fences on PR publication.
"""
from __future__ import annotations

import argparse
import copy
import hashlib
import json
import re
import sys
from datetime import datetime, timedelta, timezone
from pathlib import Path

WORKERS = tuple(f"w{i:02d}" for i in range(1, 11))
LEASE_SECONDS = 5400
HEARTBEAT_SECONDS = 600
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
STAGES = {"research", "kernel_checked", "official_checked", "submitted", "accepted"}


class CoordinationError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise CoordinationError(message)


def timepoint(value):
    require(isinstance(value, str), "timestamp must be an ISO string")
    try:
        result = datetime.fromisoformat(value.replace("Z", "+00:00"))
    except ValueError as exc:
        raise CoordinationError("invalid ISO timestamp") from exc
    require(result.tzinfo is not None, "timestamp must include timezone")
    return result.astimezone(timezone.utc)


def iso(value):
    return value.astimezone(timezone.utc).isoformat().replace("+00:00", "Z")


def content(state):
    return json.dumps(state, indent=2, sort_keys=True, ensure_ascii=False) + "\n"


def digest(state):
    return hashlib.sha256(content(state).encode()).hexdigest()


def git_blob_sha(text):
    raw = text.encode()
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def check_hash(value, length, label):
    require(isinstance(value, str) and re.fullmatch(r"[0-9a-f]{" + str(length) + "}", value),
            f"invalid {label}")


def target_id(value):
    require(isinstance(value, str) and 0 < len(value) <= 1024 and
            not any(ord(c) < 32 for c in value) and "/" not in value and "\\" not in value,
            "invalid exact target ID")
    return value


def shard(target):
    return WORKERS[int(hashlib.sha256(target_id(target).encode()).hexdigest(), 16) % 10]


def publication_branch(target):
    return "math-fleet/proof/" + hashlib.sha256(target_id(target).encode()).hexdigest()


def initial_state(now, ready=False):
    return {"schema_version": 1, "revision": 0, "updated_at": iso(timepoint(now)),
            "deployment": {"ready": ready},
            "upstream_repository": "lefttosolve2/open-math-agents",
            "config": {"worker_count": 10, "lease_seconds": LEASE_SECONDS,
                       "heartbeat_seconds": HEARTBEAT_SECONDS},
            "workers": {w: {"generation": 0, "lease": None} for w in WORKERS},
            "targets": {}, "assignments": {}, "events": []}


def validate(state):
    require(state.get("schema_version") == 1, "unsupported control schema")
    require(type(state.get("revision")) is int and state["revision"] >= 0, "invalid revision")
    require(state.get("config") == {"worker_count": 10, "lease_seconds": LEASE_SECONDS,
                                   "heartbeat_seconds": HEARTBEAT_SECONDS}, "unexpected config")
    require(set(state.get("workers", {})) == set(WORKERS), "expected ten worker records")
    require(type(state.get("deployment", {}).get("ready")) is bool, "missing deployment readiness")
    timepoint(state["updated_at"])
    for w, record in state["workers"].items():
        require(type(record["generation"]) is int and record["generation"] >= 0, "invalid worker generation")
        if record["lease"]:
            require(record["lease"]["worker_generation"] == record["generation"], "worker generation mismatch")
            lease = record["lease"]
            if live(lease, timepoint(state["updated_at"])) and lease["target"] is not None:
                paired = state.get("targets", {}).get(lease["target"], {}).get("lease")
                require(paired and paired["worker"] == w and all(paired[k] == lease[k]
                    for k in ("run_id", "worker_generation", "expires_at")), "live worker target backlink mismatch")
    for tid, record in state.get("targets", {}).items():
        target_id(tid)
        require(type(record["generation"]) is int and record["generation"] >= 0, "invalid target generation")
        lease = record.get("lease")
        if lease:
            require(lease["target_generation"] == record["generation"], "target generation mismatch")
            owner = state["workers"].get(lease["worker"], {}).get("lease")
            require(owner and all(owner[k] == lease[k] for k in ("run_id", "worker_generation", "expires_at"))
                    and owner["target"] == tid, "orphan or inconsistent target lease")
        if record.get("record"):
            require(record["record"]["stage"] in STAGES, "invalid result stage")
    for tid, owner in state.get("assignments", {}).items():
        target_id(tid)
        require(owner in WORKERS, "invalid assignment")


def live(lease, now):
    return bool(lease) and timepoint(lease["expires_at"]) > now


def worker_auth(state, action, now, require_target=False):
    worker = action.get("worker")
    require(worker in WORKERS, "unknown worker")
    lease = state["workers"][worker]["lease"]
    require(live(lease, now), "worker lease expired or absent; acquire a new generation")
    require(lease["run_id"] == action.get("run_id") and
            lease["worker_generation"] == action.get("worker_generation"), "stale worker fence")
    if lease["target"] is not None:
        require(action.get("target") == lease["target"], "current target token required")
        target = state["targets"][lease["target"]]
        tl = target["lease"]
        require(live(tl, now) and tl["worker"] == worker and tl["run_id"] == lease["run_id"] and
                tl["worker_generation"] == lease["worker_generation"] and
                tl["target_generation"] == action.get("target_generation"), "stale target fence")
    else:
        require(not require_target, "target lease required")
    return lease


def drop_target(state, worker, lease):
    tid = lease["target"]
    if tid is not None:
        current = state["targets"][tid]["lease"]
        if current and current["worker"] == worker and all(
                current[k] == lease[k] for k in ("run_id", "worker_generation")):
            state["targets"][tid]["lease"] = None
        lease["target"] = None
    # Keep unresolved publish intents: recovery must reconcile external effects.


def take_target(state, worker, lease, tid, now, purpose="research"):
    tid = target_id(tid)
    require(state["assignments"].get(tid, shard(tid)) == worker, "target belongs to another shard")
    target = state["targets"].setdefault(tid, {"generation": 0, "lease": None, "record": None,
                                             "publish_intent": None})
    require(not live(target["lease"], now), "exact target already leased")
    require(not target["record"] or target["record"]["stage"] != "accepted", "target already accepted")
    if target["record"] and target["record"]["stage"] == "submitted":
        require(purpose in {"track", "repair"}, "pending target requires explicit track or repair purpose")
    target["generation"] += 1
    lease["target"] = tid
    lease["heartbeat_at"] = iso(now)
    lease["expires_at"] = iso(now + timedelta(seconds=LEASE_SECONDS))
    target["lease"] = {**lease, "worker": worker, "target_generation": target["generation"]}
    return target


def artifact(evidence, tid, exact=False):
    art = evidence.get("artifact", {})
    check_hash(art.get("proof_sha256"), 64, "proof SHA256")
    require(art.get("target_id") == tid, "artifact target mismatch")
    require(art.get("kind") in {"helper", "research", "exact_target_proof", "exact_target_disproof"}, "invalid artifact kind")
    if exact:
        require(art["kind"] in {"exact_target_proof", "exact_target_disproof"}, "helper cannot complete exact target")
        require(art.get("path") == f"proofs/{tid}.lean", "exact target filename mismatch")
        check_hash(art.get("head_sha"), 40, "proof branch head")
    return art


def kernel_evidence(evidence, tid):
    art = artifact(evidence, tid)
    kernel = evidence.get("kernel", {})
    require(kernel.get("proof_sha256") == art["proof_sha256"] and kernel.get("exit_code") == 0 and
            kernel.get("statement_guard") is True and kernel.get("sorry_ax") is False,
            "missing exact-artifact kernel check")
    require(isinstance(kernel.get("axioms"), list) and set(kernel["axioms"]) <= ALLOWED_AXIOMS,
            "forbidden or missing axiom audit")
    require(bool(kernel.get("report_ref")), "kernel report reference required")
    return art


def official_evidence(evidence, tid, owner):
    art = kernel_evidence(evidence, tid)
    artifact(evidence, tid, exact=True)
    check = evidence.get("official_local", {})
    require(check.get("verdict") == "accepted" and check.get("proof_sha256") == art["proof_sha256"]
            and check.get("head_sha") == art["head_sha"] and bool(check.get("report_ref")),
            "official checker must accept these exact bytes and head")
    check_hash(check.get("checker_revision"), 40, "checker revision")
    review = evidence.get("independent_review", {})
    require(review.get("verdict") == "pass" and review.get("proof_sha256") == art["proof_sha256"]
            and review.get("reviewer_id") not in (None, "", owner) and bool(review.get("report_ref")),
            "independent exact-artifact review required")
    return art


def pr_url(state, value):
    pattern = r"https://github\.com/" + re.escape(state["upstream_repository"]) + r"/pull/[1-9][0-9]*"
    require(isinstance(value, str) and re.fullmatch(pattern, value), "invalid upstream PR URL")


def matching_submission(state, submission, art):
    pr_url(state, submission.get("pr_url"))
    require(all(submission.get(k) == art.get(k) for k in ("head_sha", "proof_sha256", "path")),
            "submission differs from checked artifact")


def transition(original, action):
    validate(original)
    state = copy.deepcopy(original)
    now = timepoint(action["now"])
    require(now >= timepoint(state["updated_at"]), "clock regressed; refresh clock and snapshot")
    op, worker = action["op"], action.get("worker")
    if op == "activate":
        require(worker == "w01" and state["revision"] == 0 and not state["deployment"]["ready"], "activation only during initial deployment")
        check_hash(action.get("manifest_sha256"), 64, "deployment manifest SHA256")
        state["deployment"] = {"ready": True, "manifest_sha256": action["manifest_sha256"]}
    elif op == "acquire":
        require(worker in WORKERS and isinstance(action.get("run_id"), str) and action["run_id"], "worker and unique run_id required")
        if not state["deployment"]["ready"]:
            return state, {"outcome": "deployment_not_ready", "changed": False}
        wr = state["workers"][worker]
        if live(wr["lease"], now):
            return state, {"outcome": "already_owned" if wr["lease"]["run_id"] == action["run_id"] else "busy",
                           "changed": False, "lease": wr["lease"]}
        if wr["lease"]:
            drop_target(state, worker, wr["lease"])
        wr["generation"] += 1
        wr["lease"] = {"run_id": action["run_id"], "worker_generation": wr["generation"],
                       "target": None, "started_at": iso(now), "heartbeat_at": iso(now),
                       "expires_at": iso(now + timedelta(seconds=LEASE_SECONDS))}
        if action.get("target") is not None:
            take_target(state, worker, wr["lease"], action["target"], now, action.get("purpose", "research"))
    else:
        require(state["deployment"]["ready"], "deployment not ready")
        lease = worker_auth(state, action, now, op in {"release_target", "record", "authorize_publish", "reconcile_publish"})
        tid = lease["target"]
        target = state["targets"].get(tid)
        if op == "take":
            require(tid is None, "release current target before taking another")
            take_target(state, worker, lease, action["target"], now, action.get("purpose", "research"))
        elif op == "heartbeat":
            lease.update(heartbeat_at=iso(now), expires_at=iso(now + timedelta(seconds=LEASE_SECONDS)))
            if target:
                target["lease"].update(heartbeat_at=lease["heartbeat_at"], expires_at=lease["expires_at"])
        elif op in {"release_target", "finish"}:
            require(bool(action.get("reason")), "release reason required")
            drop_target(state, worker, lease)
            if op == "finish":
                state["workers"][worker]["lease"] = None
        elif op == "reassign":
            require(worker == "w01", "only coordinator w01 may reassign")
            reassigned = target_id(action["assignment_target"])
            require(action.get("new_worker") in WORKERS, "invalid destination worker")
            require(not live(state["targets"].get(reassigned, {}).get("lease"), now), "cannot transfer active target")
            state["assignments"][reassigned] = action["new_worker"]
        elif op == "record":
            stage, evidence = action["stage"], copy.deepcopy(action.get("evidence", {}))
            require(stage in STAGES - {"accepted"}, "acceptance requires observe_acceptance")
            require(not target["record"] or target["record"]["stage"] != "accepted", "accepted result is immutable")
            if target["record"] and target["record"]["stage"] == "submitted":
                pending = target["record"]["evidence"]["submission"]
                require(stage != "submitted" and action.get("repair_pr_url") == pending["pr_url"] and
                        action.get("expected_submitted_head") == pending["head_sha"],
                        "pending record requires explicit same-PR repair and expected submitted head")
                target["submission_history"] = (target.get("submission_history", []) + [copy.deepcopy(target["record"])])[-25:]
                target["repair_pr_url"] = pending["pr_url"]
            intent = target.get("publish_intent")
            if stage == "submitted":
                require(target["record"] and target["record"]["stage"] == "official_checked", "official check required before submission")
                require(intent and intent["state"] == "authorized" and live(intent, now) and
                        intent["worker"] == worker and intent["run_id"] == action["run_id"] and
                        intent["worker_generation"] == action["worker_generation"] and
                        intent["target_generation"] == action["target_generation"] and
                        intent["nonce"] == action.get("publish_nonce"), "missing current publish intent")
                previous = copy.deepcopy(target["record"]["evidence"])
                matching_submission(state, evidence.get("submission", {}), previous["artifact"])
                require(not target.get("repair_pr_url") or evidence["submission"]["pr_url"] == target["repair_pr_url"],
                        "repair must update the original PR")
                previous["submission"] = evidence["submission"]
                evidence = previous
                intent["state"] = "reconciled_existing"
            else:
                require(not intent or intent["state"] != "authorized", "reconcile unresolved publication before changing artifact")
                if stage == "kernel_checked":
                    kernel_evidence(evidence, tid)
                if stage == "official_checked":
                    official_evidence(evidence, tid, worker)
            target["record"] = {"stage": stage, "owner": worker, "updated_at": iso(now), "evidence": evidence}
        elif op == "authorize_publish":
            require(target["record"] and target["record"]["stage"] == "official_checked", "official check required")
            art = official_evidence(target["record"]["evidence"], tid, target["record"]["owner"])
            old = target.get("publish_intent")
            require(not old or old["state"] != "authorized", "unresolved publish intent: reconcile GitHub before retry")
            require(isinstance(action.get("publish_nonce"), str) and len(action["publish_nonce"]) >= 16, "unique publication nonce required")
            target["publish_intent"] = {"state": "authorized", "nonce": action["publish_nonce"], "worker": worker,
                "run_id": action["run_id"], "worker_generation": action["worker_generation"],
                "target_generation": action["target_generation"], "target": tid, "proof_sha256": art["proof_sha256"],
                "head_sha": art["head_sha"], "branch": publication_branch(tid),
                "repair_pr_url": target.get("repair_pr_url"),
                "expires_at": iso(min(timepoint(lease["expires_at"]), now + timedelta(seconds=600)))}
        elif op == "reconcile_publish":
            intent, lookup = target.get("publish_intent"), action.get("lookup", {})
            require(intent and intent["state"] == "authorized", "no unresolved publication")
            require(lookup.get("complete") is True and lookup.get("branch") == intent["branch"] and
                    0 <= (now - timepoint(lookup["checked_at"])).total_seconds() <= 300 and
                    bool(lookup.get("source_urls")), "fresh complete exact-branch and exact-PR lookup required")
            if lookup.get("submission"):
                matching_submission(state, lookup["submission"], target["record"]["evidence"]["artifact"])
                require(not target.get("repair_pr_url") or lookup["submission"]["pr_url"] == target["repair_pr_url"],
                        "repair reconciliation must retain original PR")
                target["record"]["evidence"]["submission"] = lookup["submission"]
                target["record"]["stage"] = "submitted"
                intent["state"] = "reconciled_existing"
            else:
                require(lookup.get("matching_pr_count") == 0, "absence not established")
                intent["state"] = "reconciled_absent"
            intent["reconciliation"] = lookup
        elif op == "observe_acceptance":
            observed = target_id(action["observed_target"])
            target = state["targets"].get(observed)
            require(target and target.get("record") and target["record"]["stage"] == "submitted", "existing submitted record required")
            ev = target["record"]["evidence"]
            art = artifact(ev, observed, exact=True)
            matching_submission(state, ev["submission"], art)
            ci, merge = action.get("official_ci", {}), action.get("merge", {})
            require(ci.get("conclusion") == "success" and ci.get("head_sha") == art["head_sha"] and
                    ci.get("proof_sha256") == art["proof_sha256"], "CI does not verify submitted bytes/head")
            require(isinstance(ci.get("run_url"), str) and re.fullmatch(r"https://github\.com/" +
                    re.escape(state["upstream_repository"]) + r"/actions/runs/[1-9][0-9]*", ci["run_url"]), "official CI run URL required")
            matching_submission(state, merge, art)
            require(merge.get("merged") is True and merge["pr_url"] == ev["submission"]["pr_url"], "matching upstream merge required")
            check_hash(merge.get("merge_commit_sha"), 40, "merge commit")
            ev.update(official_ci=ci, merge=merge)
            target["record"].update(stage="accepted", updated_at=iso(now),
                scope="intermediate_step" if re.search(r"\.R\d+\.H\d+(?:\.|$)", observed) else "complete_formal_target")
        else:
            raise CoordinationError("unknown operation")
    state["revision"] += 1
    state["updated_at"] = iso(now)
    state["events"] = (state["events"] + [{"revision": state["revision"], "at": iso(now), "op": op,
        "worker": worker, "run_id": action.get("run_id"), "target": action.get("target")}])[-100:]
    validate(state)
    return state, {"outcome": "planned", "changed": True, "worker": state["workers"].get(worker),
                   "target": state["targets"].get(action.get("target"))}


def plan(state, action, blob_sha, head_sha):
    check_hash(blob_sha, 40, "CONTROL blob SHA")
    check_hash(head_sha, 40, "branch head SHA")
    new, result = transition(state, action)
    encoded = content(new)
    return {"schema_version": 1, "requires": {"control_blob_sha": blob_sha, "branch_head_sha": head_sha,
        "state_revision": state["revision"], "state_sha256": digest(state)}, "action": action,
        "result": result, "proposed_state": new, "proposed_content": encoded,
        "confirmation": {"control_blob_sha": git_blob_sha(encoded), "state_sha256": digest(new),
                         "state_revision": new["revision"]},
        "remote_write_performed": False,
        "protocol": "If changed: create tree/commit on captured head; update_ref with expected_sha and force=false; read back ref and CONTROL blob. Timeout means UNKNOWN: read back before retry. A failed CAS invalidates this proposal. Publication additionally requires a current live fence and reconciled canonical branch/PR lookup; external GitHub cannot atomically enforce the application fence."}


def verify_proposal(proposal, current, blob_sha, head_sha):
    expected = proposal["requires"]
    require(expected == {"control_blob_sha": blob_sha, "branch_head_sha": head_sha,
                         "state_revision": current["revision"], "state_sha256": digest(current)}, "CAS precondition changed; re-read and re-plan")
    rebuilt = plan(current, proposal["action"], blob_sha, head_sha)
    require(proposal == rebuilt, "proposal content or evidence was altered")
    return {"valid_for_snapshot": True, "remote_write_performed": False,
            "requires_remote_cas_and_readback": True}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    init = commands.add_parser("init")
    init.add_argument("--now", required=True)
    init.add_argument("--ready", action="store_true")
    init.add_argument("--output")
    mapping = commands.add_parser("shard")
    mapping.add_argument("target")
    for name in ("plan", "verify-proposal"):
        sub = commands.add_parser(name)
        sub.add_argument("--state", required=True)
        sub.add_argument("--blob-sha", required=True)
        sub.add_argument("--head-sha", required=True)
        sub.add_argument("--action" if name == "plan" else "--proposal", required=True)
        sub.add_argument("--output")
    args = parser.parse_args()
    read = lambda path: json.loads(Path(path).read_text())
    try:
        if args.command in {"plan", "verify-proposal"}:
            require(git_blob_sha(Path(args.state).read_text()) == args.blob_sha,
                    "local CONTROL bytes do not match fetched blob SHA; do not reformat the snapshot")
        if args.command == "init":
            result = initial_state(args.now, args.ready)
        elif args.command == "shard":
            result = {"target": args.target, "worker": shard(args.target), "publication_branch": publication_branch(args.target)}
        elif args.command == "plan":
            result = plan(read(args.state), read(args.action), args.blob_sha, args.head_sha)
        else:
            result = verify_proposal(read(args.proposal), read(args.state), args.blob_sha, args.head_sha)
        output = content(result)
        if getattr(args, "output", None):
            Path(args.output).write_text(output)
        else:
            sys.stdout.write(output)
        return 0
    except (CoordinationError, KeyError, TypeError, ValueError, OSError) as exc:
        print(json.dumps({"error": str(exc), "remote_write_performed": False}), file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
