#!/usr/bin/env python3
"""Reproduce the narrow source/guard repair checks; never invoke Lean or a network."""

from pathlib import Path
import difflib
import hashlib
import json
import re
import runpy


HERE = Path(__file__).resolve().parent
WORKSPACE = HERE.parent
INPUTS = HERE / "inputs"

ORIGINAL_SOURCE_SHA256 = "a4277d148c8384f2e61b97e1c3dafc0ff329ca730666f3ecbe756e9322f5830f"
REPAIRED_SOURCE_SHA256 = "919c815cffb460cf738aeeb50ff7b5aaf63960d52cc5d9503cbc1c984d1bc300"
GUARD_SHA256 = "f53e7fe7c319a1711e3616d7e7182dc4552d8aa8932ba6d402cdd1f0a3bc0c0f"
POLICY_SNAPSHOT_SHA256 = "e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf"
OLD_PROOF = "    exact congrArg Subtype.val heq\n".encode()
NEW_PROOF = (
    "    exact congrArg\n"
    "      (fun z : {l : List ℕ // (∀ a ∈ l, 0 < a) ∧ l.sum ≤ n} => z.1) heq\n"
).encode()


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def record(path):
    raw = path.read_bytes()
    return {
        "path": str(path.relative_to(HERE)),
        "sha256": sha(raw),
        "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
        "bytes": len(raw),
        "lines": len(raw.splitlines()),
    }


def headers(text):
    """These fixed inputs have no ':=' within a theorem's declared type."""
    result = []
    pattern = r"(?m)^(private )?theorem ([A-Za-z_][A-Za-z0-9_']*)\b([\s\S]*?) :="
    for m in re.finditer(pattern, text):
        result.append({
            "name": m.group(2),
            "private": bool(m.group(1)),
            "raw_header": m.group(0)[:-3],
        })
    return result


def normalized_header(text):
    return "".join(text.replace("_root_.FactorizationChainCount.", "").split())


original = (INPUTS / "FactorizationChainCount.original.lean").read_bytes()
source = (HERE / "FactorizationChainCount.lean").read_bytes()
original_guard = (INPUTS / "FactorizationChainCount.original.guard.lean").read_bytes()
guard = (HERE / "FactorizationChainCount.guard.lean").read_bytes()
assert sha(original) == ORIGINAL_SOURCE_SHA256
assert sha(source) == REPAIRED_SOURCE_SHA256
assert sha(guard) == sha(original_guard) == GUARD_SHA256
assert original.count(OLD_PROOF) == 1
assert source == original.replace(OLD_PROOF, NEW_PROOF)

original_headers = headers(original.decode())
source_headers = headers(source.decode())
guard_headers = headers(guard.decode())
assert source_headers == original_headers
public = [x for x in source_headers if not x["private"]]
private = [x for x in source_headers if x["private"]]
assert len(public) == len(guard_headers) == 13
assert len(private) == 1
assert [x["name"] for x in public] == [x["name"] for x in guard_headers]
statement_checks = []
for expected, checked in zip(public, guard_headers):
    assert normalized_header(expected["raw_header"]) == normalized_header(checked["raw_header"])
    statement_checks.append({
        "name": "FactorizationChainCount." + expected["name"],
        "guard_name": "OMA.Research.FactorizationChainCount.Guards." + checked["name"],
        "original_statement_unchanged": True,
        "normalized_guard_type_equal": True,
        "normalized_header_sha256": sha(normalized_header(expected["raw_header"]).encode()),
    })

expected_patch = "".join(difflib.unified_diff(
    original.decode().splitlines(keepends=True), source.decode().splitlines(keepends=True),
    fromfile="resume2-counting/FactorizationChainCount.lean",
    tofile="resume2-ci-repair-chain/FactorizationChainCount.lean",
))
assert (HERE / "CHANGES.patch").read_text() == expected_patch

# This reviewed, unchanged adapter snapshot is used only for its pure lexical
# policy and assembly functions. It is not the w09 CI adapter byte identity.
policy_path = INPUTS / "adapter.policy.snapshot.py"
assert sha(policy_path.read_bytes()) == POLICY_SNAPSHOT_SHA256
adapter = runpy.run_path(str(policy_path), run_name="chain_repair_policy_preflight")
source_code = adapter["check_source_policy"](source, "source")
guard_code = adapter["check_source_policy"](guard, "guard")
item = json.loads((INPUTS / "ORIGINAL_HELPER_REQUEST.json").read_text())
assert item["declarations"] == [
    {"name": x["name"], "guard_name": x["guard_name"]} for x in statement_checks
]
assembled, audit = adapter["assembled_bytes"](item, source, guard)
assert audit == (INPUTS / "audit.lean").read_bytes()
assert len(source) <= adapter["MAX_SOURCE_BYTES"]
assert len(guard) <= adapter["MAX_GUARD_BYTES"]
(HERE / "assembled.lean").write_bytes(assembled)

ci = json.loads((INPUTS / "SELECTED_CI_EVIDENCE.json").read_text())
invocation = json.loads((INPUTS / "invocation.json").read_text())
log = (INPUTS / "compile.log").read_text()
assert invocation["exit_code"] == 1
assert not invocation["timed_out"]
assert ci["original_helper_result"]["status"] == "rejected"
assert len(re.findall(r"(?m)^.*\.lean:\d+:\d+: error:", log)) == 1
assert "congrArg Subtype.val heq" in log

# Retained sibling files are checked when this packet is run in its original
# project tree. The packet's copied evidence suffices when moved on its own.
external_checks = []
checks = {
    "resume2-counting/FactorizationChainCount.lean": ORIGINAL_SOURCE_SHA256,
    "resume2-container-request/guards/FactorizationChainCount.guard.lean": GUARD_SHA256,
    "resume2-ci-46372248995/evidence/factorization-chain-count/source.lean": ORIGINAL_SOURCE_SHA256,
    "resume2-ci-46372248995/evidence/factorization-chain-count/guard.lean": GUARD_SHA256,
    "resume2-container-request/request.json": "4ac503295b4aa3c91bc66b24b78b1046ff3cb69acd6f55a161ae50a0b6e43999",
    "resume2-structural-request/request.json": "c7460606bc59377efcd0c474114095d6262da53cf8c68ebf142b1f0f65e9be2e",
}
for name, expected in checks.items():
    path = WORKSPACE / name
    present = path.exists()
    if present:
        assert sha(path.read_bytes()) == expected
    external_checks.append({"path": name, "present": present, "sha256": expected,
                            "unchanged_verified": present})

result = {
    "status": "pass_source_repair_and_guard_preservation_checks_only",
    "repair_compiled": False,
    "repair_kernel_checked": False,
    "repair_actual_axioms_checked": False,
    "original_ci_run": ci["run_id"],
    "original_ci_attempt": ci["run_attempt"],
    "original_ci_status": "rejected",
    "original_compiler_exit_code": invocation["exit_code"],
    "original_reported_error_count": 1,
    "single_exact_proof_replacement": True,
    "public_statement_count": len(public),
    "private_statement_count": len(private),
    "all_public_and_private_statements_unchanged": True,
    "guard_byte_for_byte_unchanged": True,
    "guard_type_check_method": "textual headers, remove root namespace qualifiers, normalize whitespace",
    "pure_policy_preflight": "pass_using_unchanged_reviewed_adapter_snapshot",
    "policy_snapshot_sha256": POLICY_SNAPSHOT_SHA256,
    "policy_snapshot_is_ci_adapter_byte_identity": False,
    "no_lean_or_network_invocation": True,
    "statements": statement_checks,
    "external_originals_and_requests": external_checks,
    "files": [record(HERE / name) for name in [
        "FactorizationChainCount.lean", "FactorizationChainCount.guard.lean",
        "assembled.lean", "CHANGES.patch", "verify_repair.py",
    ]],
}
(HERE / "SOURCE_CHECK.json").write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n")
print(json.dumps({"status": result["status"], "public_statements": len(public),
                  "source_sha256": sha(source), "guard_sha256": sha(guard),
                  "assembled_sha256": sha(assembled)}, indent=2))
