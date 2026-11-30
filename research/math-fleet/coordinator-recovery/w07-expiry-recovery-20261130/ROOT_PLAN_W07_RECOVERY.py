#!/usr/bin/env python3
"""Plan one original-CLI expiry-recovery phase locally; never writes a remote."""
import argparse
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import subprocess
import sys

sys.dont_write_bytecode = True
SOURCE_SHA = "d21d46667e89f98fc6fae5f2087e22f2c9a054f23297db30f096148efe0a1af0"
SOURCE = Path(__file__).resolve().parents[2] / "open-math-agents/research/math-fleet/tools/coordination.py"
REPO = "tharunekam/open-math-agents"
OLD_RUN = "w07-proof-continuation-20261130T0705Z"
TARGET = "Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R47.H1"
OLD_EXPIRY = "2026-11-30T10:10:18Z"
sha = lambda b: hashlib.sha256(b).hexdigest()
blob = lambda b: hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()


def main():
    if not __debug__:
        raise RuntimeError("Run without Python optimization; all guards are required")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--phase", required=True, choices=("acquire", "finish"))
    parser.add_argument("--snapshot", required=True, type=Path)
    parser.add_argument("--metadata", required=True, type=Path)
    parser.add_argument("--run-id", required=True)
    parser.add_argument("--output-dir", required=True, type=Path)
    args = parser.parse_args()
    assert sha(SOURCE.read_bytes()) == SOURCE_SHA, "original coordinator bytes changed"
    meta = json.loads(args.metadata.read_bytes())
    for key in ("head", "tree", "blob"):
        assert re.fullmatch(r"[0-9a-f]{40}", meta[key]), "invalid " + key
    assert meta.get("repository", REPO) == REPO
    assert meta.get("branch", "research/math-fleet-control") == "research/math-fleet-control"
    raw = args.snapshot.read_bytes()
    assert blob(raw) == meta["blob"], "raw snapshot Git blob mismatch; do not reformat it"
    spec = importlib.util.spec_from_file_location("original_coordinator", SOURCE)
    c = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(c)
    state = json.loads(raw)
    c.validate(state)
    now = datetime.now(timezone.utc)
    assert now >= c.timepoint(state["updated_at"]), "clock regressed; fetch current snapshot"
    assert state["deployment"]["ready"] is True
    own = state["workers"]["w07"]
    lease = own["lease"]
    assert isinstance(args.run_id, str) and args.run_id.strip() and args.run_id != OLD_RUN
    assert not any(ord(ch) < 32 for ch in args.run_id), "invalid recovery run id"
    assert isinstance(lease, dict), "expected exact w07 lease is absent"
    action = {"op": args.phase, "worker": "w07", "run_id": args.run_id,
              "target": None, "now": c.iso(now)}
    if args.phase == "acquire":
        assert own["generation"] == lease["worker_generation"] == 5, "old worker generation changed"
        assert lease["run_id"] == OLD_RUN and lease["target"] == TARGET, "old worker fence changed"
        assert c.timepoint(lease["expires_at"]) == c.timepoint(OLD_EXPIRY), "old expiration changed"
        assert not c.live(lease, now), "old worker lease is live"
        target = state["targets"][TARGET]
        paired = target["lease"]
        assert isinstance(paired, dict), "expected paired target lease is absent"
        assert paired["worker"] == "w07" and paired["target"] == TARGET
        assert all(paired[k] == lease[k] for k in ("run_id", "worker_generation", "expires_at"))
        assert paired["target_generation"] == target["generation"] and not c.live(paired, now)
        recorded = [w.get("lease") for w in state["workers"].values()]
        recorded += list(state["events"])
        recorded += [t.get(k) for t in state["targets"].values() for k in ("lease", "publish_intent")]
        assert all(not r or r.get("run_id") != args.run_id for r in recorded), "recovery run id already recorded"
    else:
        assert own["generation"] == lease["worker_generation"] == 6, "recovery generation changed"
        assert lease["run_id"] == args.run_id and lease["target"] is None, "recovery fence changed"
        assert c.live(lease, now), "recovery lease expired; do not finish another generation"
        action.update(worker_generation=6, reason="Completed expired w07 lease recovery; release target-free recovery generation for the main worker continuation.")

    out = args.output_dir
    out.mkdir(parents=True, exist_ok=True)
    assert not any(out.iterdir()), "output directory must be empty"
    (out / "action.json").write_text(c.content(action), encoding="utf-8")
    common = ["--state", str(args.snapshot.resolve()), "--blob-sha", meta["blob"], "--head-sha", meta["head"]]
    cli = [sys.executable, "-B", str(SOURCE)]
    subprocess.run(cli + ["plan", *common, "--action", str(out / "action.json"), "--output", str(out / "proposal.json")], check=True)
    subprocess.run(cli + ["verify-proposal", *common, "--proposal", str(out / "proposal.json"), "--output", str(out / "verification.json")], check=True)
    p = json.loads((out / "proposal.json").read_bytes())
    v = json.loads((out / "verification.json").read_bytes())
    assert v == {"valid_for_snapshot": True, "remote_write_performed": False, "requires_remote_cas_and_readback": True}
    new = p["proposed_state"]
    assert p["result"]["changed"] is True and p["result"]["outcome"] == "planned"
    assert p["action"] == action and p["remote_write_performed"] is False
    assert new["revision"] == state["revision"] + 1 and new["updated_at"] == action["now"]
    same = lambda a, b: c.content(a) == c.content(b)
    assert set(new) == set(state)
    assert all(same(new[k], state[k]) for k in state if k not in {"workers", "targets", "revision", "updated_at", "events"})
    assert set(new["workers"]) == set(state["workers"])
    assert all(same(new["workers"][w], state["workers"][w]) for w in state["workers"] if w != "w07")
    after = new["workers"]["w07"]
    assert set(after) == set(own) and after["generation"] == 6
    assert all(same(after[k], own[k]) for k in own if k not in {"generation", "lease"})
    assert set(new["targets"]) == set(state["targets"])
    if args.phase == "acquire":
        assert after["lease"] == {"run_id": args.run_id, "worker_generation": 6, "target": None,
            "started_at": action["now"], "heartbeat_at": action["now"],
            "expires_at": c.iso(now + c.timedelta(seconds=c.LEASE_SECONDS))}
        assert all(same(new["targets"][t], state["targets"][t]) for t in state["targets"] if t != TARGET)
        old_target, new_target = state["targets"][TARGET], new["targets"][TARGET]
        assert set(old_target) == set(new_target) and new_target["lease"] is None
        assert all(same(new_target[k], old_target[k]) for k in old_target if k != "lease")
    else:
        assert after["lease"] is None and same(new["targets"], state["targets"])
    event = {"revision": new["revision"], "at": action["now"], "op": args.phase,
             "worker": "w07", "run_id": args.run_id, "target": None}
    assert new["events"] == (state["events"] + [event])[-100:]
    content = p["proposed_content"]
    encoded = content.encode("utf-8")
    assert content == c.content(new) and blob(encoded) == p["confirmation"]["control_blob_sha"]
    assert sha(encoded) == p["confirmation"]["state_sha256"]
    (out / "CONTROL.proposed.json").write_bytes(encoded)
    audit = {"status": "PASS", "phase": args.phase, "original_source_sha256": SOURCE_SHA,
        "old_worker_fence_required_for_acquire": {"worker_generation": 5, "run_id": OLD_RUN, "target": TARGET, "expires_at": OLD_EXPIRY},
        "new_worker_fence": {"worker_generation": 6, "run_id": args.run_id, "target": None},
        "target_records_evidence_generations_publish_intents_and_assignments_preserved": True,
        "all_other_workers_including_w03_preserved": True, "unknown_nonlease_fields_preserved": True,
        "only_matching_expired_target_lease_cleared_on_acquire": args.phase == "acquire",
        "all_targets_unchanged_on_finish": args.phase == "finish", "event_tail_rule_verified": True,
        "original_python_plan_and_verify_passed": True, "remote_write_performed": False}
    (out / "preservation.json").write_text(c.content(audit), encoding="utf-8")
    chunks, offset = [], 0
    while offset < len(content):
        end = min(len(content), offset + 24000)
        while True:
            record = {"chunk_index": len(chunks), "content": content[offset:end]}
            data = (json.dumps(record, ensure_ascii=False, separators=(",", ":")) + "\n").encode()
            if len(data) <= 30000:
                break
            end -= max(1, (len(data)-30000)//2)
        assert end > offset
        name = "CONTROL.chunk-" + str(len(chunks)) + ".json"
        (out / name).write_bytes(data)
        chunks.append({"path": str(out/name), "chunk_index": len(chunks), "bytes": len(data), "sha256": sha(data)})
        offset = end
    assert "".join(json.loads(Path(r["path"]).read_bytes())["content"] for r in chunks).encode() == encoded
    result = {"status": "READY_FOR_ROOT_CAS", "phase": args.phase, "repository": REPO,
        "expected_head": meta["head"], "base_tree": meta["tree"], "expected_blob": meta["blob"],
        "expected_revision": state["revision"], "action": action, "confirmation": p["confirmation"],
        "resulting_worker_generation": 6, "resulting_worker_lease": after["lease"],
        "content_bytes": len(encoded), "chunks": chunks, "source_sha256": SOURCE_SHA,
        "wrapper_sha256": sha(Path(__file__).read_bytes()),
        "preservation_sha256": sha((out/"preservation.json").read_bytes()),
        "remote_write_performed": False, "requires_expected_head_CAS_and_readback": True,
        "next_phase_requires_fresh_confirmed_snapshot": args.phase == "acquire"}
    (out/"metadata.json").write_text(c.content(result), encoding="utf-8")
    print(json.dumps(result, separators=(",", ":")))


if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        print(json.dumps({"error": str(error), "remote_write_performed": False}), file=sys.stderr)
        sys.exit(2)
