#!/usr/bin/env python3
"""Check saved independent GitHub readback, exact request, and pure adapter gates."""
from pathlib import Path
import hashlib
import json
import re
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
INPUTS = HERE / "inputs"
COMMIT = "9838a609451b08e489162124b6778616fe02ff10"
REQUEST_SHA = "d936fdb9281a504bfdc00cd064db3ee97d0b38dd451cca35109ff415be6e158b"
KEY = "ff42ce93c5737fc01dceefe8f5fae452c46c218f7e46d926f5d1758c799a21ba"
ADAPTER_SHA = "e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf"
PREFIX = "research/math-fleet/workers/w09/runs/20261130T035545Z/"


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def headers(raw):
    return re.findall(r"(?ms)^theorem\s+([A-Za-z_][A-Za-z0-9_']*)\b(.*?)\s:=", raw.decode())


raw = (INPUTS / "request.json").read_bytes()
assert sha(raw) == REQUEST_SHA
assert raw == (ROOT / "resume2-ci-repair-request/request.json").read_bytes()
assert len(raw) == 14717
adapter_path = INPUTS / "adapter.snapshot.py"
assert sha(adapter_path.read_bytes()) == ADAPTER_SHA
assert adapter_path.read_bytes() == (ROOT / "resume2-helper-request/adapter/verify.py").read_bytes()
adapter = runpy.run_path(str(adapter_path), run_name="independent_repair_binding_preflight")
request = adapter["validate_request"](raw)
assert adapter["verification_key"](request) == KEY
pins = json.loads((ROOT / "resume2-ci-46372248995/evidence/provenance.json").read_text())["pins"]
assert adapter["PINS"] == pins
canonical_helpers = []
for helper in request["helpers"]:
    entry = {"declarations": helper["declarations"]}
    for role in ["source", "guard"]:
        entry[role] = {"path": helper[role]["path"], "sha256": helper[role]["sha256"]}
    canonical_helpers.append(entry)
canonical_key_input = json.dumps({"pins": pins, "helpers": canonical_helpers},
                                 sort_keys=True, separators=(",", ":")).encode()
assert sha(canonical_key_input) == KEY
(HERE / "VERIFICATION_KEY_INPUT.json").write_bytes(canonical_key_input)

receipts = json.loads((HERE / "REMOTE_READBACK.json").read_text())
assert receipts["input_commit"] == COMMIT and receipts["independent_live_github_reads"] == 8
remote_by_key = {(x["helper"], x["role"]): x for x in receipts["files"]}
assert len(remote_by_key) == 8
original = json.loads((INPUTS / "original_request.json").read_text())
old_by_id = {h["id"]: h for h in original["helpers"]}
preflight = json.loads((INPUTS / "author_preflight.json").read_text())
preflight_by_id = {h["id"]: h for h in preflight["helpers"]}
source_guard_bytes = 0
all_names = []
results = []
assembled_dir = HERE / "assembled"
assembled_dir.mkdir(exist_ok=True)

for helper in request["helpers"]:
    hid = helper["id"]
    data = {}
    sizes = {}
    for role, limit in [("source", adapter["MAX_SOURCE_BYTES"]), ("guard", adapter["MAX_GUARD_BYTES"])]:
        ref = helper[role]
        assert ref["commit"] == COMMIT
        assert ref["path"].startswith(PREFIX)
        receipt = remote_by_key[(hid, role)]
        assert receipt["repository"] == "tharunekam/open-math-agents"
        assert receipt["commit"] == ref["commit"]
        assert receipt["repository_path"] == ref["path"]
        remote = (HERE / receipt["remote_copy"]).read_bytes()
        local = (ROOT / ref["path"][len(PREFIX):]).read_bytes()
        assert remote == local
        assert sha(remote) == ref["sha256"] == receipt["sha256"]
        assert blob(remote) == ref["git_blob"] == receipt["git_blob"] == receipt["reported_git_blob"]
        assert len(remote) == receipt["bytes"] <= limit
        data[role] = remote
        sizes[role] = len(remote)
        source_guard_bytes += len(remote)

    source_headers = headers(data["source"])
    guard_headers = headers(data["guard"])
    assert len(source_headers) == len(guard_headers) == len(helper["declarations"])
    assert [h[0] for h in source_headers] == [d["name"].split(".")[-1] for d in helper["declarations"]]
    assert [h[0] for h in guard_headers] == [d["guard_name"].split(".")[-1] for d in helper["declarations"]]
    if hid in old_by_id:
        old = old_by_id[hid]
        assert helper["declarations"] == old["declarations"]
        evidence = ROOT / "resume2-ci-46372248995/evidence" / hid
        assert headers((evidence / "source.lean").read_bytes()) == source_headers
        assert (evidence / "guard.lean").read_bytes() == data["guard"]
        assert sha(data["guard"]) == old["guard"]["sha256"]
        type_basis = "original public source headers identical; guard bytes and full declaration list identical"
    else:
        assert hid == "container-order-arithmetic"
        normalize = lambda text: "".join(text.replace("_root_.ContainerOrderArithmetic.", "").split())
        assert all(normalize(s[1]) == normalize(g[1]) for s, g in zip(source_headers, guard_headers))
        assert b"open scoped BigOperators" in data["source"]
        assert b"open scoped BigOperators" in data["guard"]
        type_basis = "all six complete source and guard type headers match after qualification/whitespace normalization"

    assembled, audit = adapter["assembled_bytes"](helper, data["source"], data["guard"])
    names = [d[k] for d in helper["declarations"] for k in ["name", "guard_name"]]
    assert audit == ("\n".join("#print axioms _root_." + n for n in names) + "\n").encode()
    all_names.extend(names)
    expected = preflight_by_id[hid]
    assert sha(assembled) == expected["assembled_sha256"]
    assert len(assembled) == expected["assembled_bytes"]
    assert sha(audit) == expected["audit_sha256"]
    assert assembled == (ROOT / "resume2-ci-repair-request" / (hid + ".assembled.lean")).read_bytes()
    (assembled_dir / (hid + ".lean")).write_bytes(assembled)
    (assembled_dir / (hid + ".audit.lean")).write_bytes(audit)
    results.append({"id": hid, "pairs": len(helper["declarations"]), "sizes": sizes,
                    "assembly_sha256": sha(assembled), "assembly_bytes": len(assembled),
                    "audit_sha256": sha(audit), "type_preservation_basis": type_basis,
                    "source_and_guard_policy": "pass", "remote_equals_local": True})

assert len(request["helpers"]) == 4
assert source_guard_bytes == 61845 <= adapter["MAX_BATCH_BYTES"]
assert len(all_names) == len(set(all_names)) == 114
assert sum(x["pairs"] for x in results) == 57 <= 64
assert all(1 <= x["pairs"] <= 32 for x in results)
assert all_names == json.loads((ROOT / "resume2-ci-repair-request/EXPECTED_AXIOM_NAMES.json").read_text())
old_results = json.loads((ROOT / "resume2-ci-46372248995/evidence/result.json").read_text())
accepted = [h for h in old_results["helpers"] if h["status"] == "kernel_checked"]
assert len(accepted) == 1
accepted_id = accepted[0]["id"]
accepted_names = {d[k] for d in old_by_id[accepted_id]["declarations"] for k in ["name", "guard_name"]}
assert accepted_id not in {h["id"] for h in request["helpers"]}
assert not accepted_names.intersection(all_names)
review_records = []
for item in preflight["source_and_guard_reviews"]:
    assert sha((ROOT / item["path"]).read_bytes()) == item["sha256"]
    review_records.append(item)

report = {
    "status": "pass_independent_immutable_binding_and_adapter_preflight_review",
    "request_sha256": sha(raw), "request_git_blob": blob(raw), "request_bytes": len(raw),
    "input_commit": COMMIT, "verification_key": KEY,
    "key_recomputed_with_adapter": True, "key_independently_recomputed": True,
    "adapter_sha256": ADAPTER_SHA, "adapter_unchanged": True,
    "runtime_pins_equal_original_ci_pins": True,
    "independent_remote_file_reads": 8, "all_remote_byte_hash_and_blob_checks_pass": True,
    "helpers": results, "helper_count": 4, "pairs": 57, "expected_axiom_reports": 114,
    "all_report_names_distinct": True, "source_guard_bytes": source_guard_bytes,
    "caps": {"request": 32768, "source": adapter["MAX_SOURCE_BYTES"],
             "guard": adapter["MAX_GUARD_BYTES"], "batch": adapter["MAX_BATCH_BYTES"],
             "helpers": 4, "pairs_per_helper": 32, "pairs_per_batch": 64},
    "all_caps_satisfied": True, "accepted_exponent_helper_excluded": True,
    "accepted_helper_id": accepted_id, "prior_reviews_hash_bound": review_records,
    "no_source_or_guard_edits": True, "no_remote_mutations": True,
    "activation_not_performed": True, "new_compilation_performed": False,
    "new_kernel_checked": False, "new_actual_axioms_checked": False,
}
(HERE / "BINDING_CHECK.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps({k: report[k] for k in ["status", "request_sha256", "verification_key",
                                     "independent_remote_file_reads", "pairs", "expected_axiom_reports",
                                     "source_guard_bytes", "all_caps_satisfied"]}, indent=2))
