#!/usr/bin/env python3
"""Independent byte/type/policy checks for the root-authored kernel repair."""
from pathlib import Path
import difflib
import hashlib
import json
import re
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
EVIDENCE = ROOT / "resume2-ci-46372248995/evidence/bounded-orbit-kernel-lift-counting"
REPAIR = ROOT / "resume2-ci-repair-kernel"


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def info(path):
    raw = path.read_bytes()
    return {"path": str(path.relative_to(ROOT)), "sha256": digest(raw),
            "bytes": len(raw), "git_blob": hashlib.sha1(
                b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


original = (EVIDENCE / "source.lean").read_bytes()
source = (REPAIR / "KernelLiftCounting.lean").read_bytes()
guard = (REPAIR / "KernelLiftCounting.guard.lean").read_bytes()
assert digest(original) == "9e98d91b0311de3e3573fc33d8e0f74109069c2f9321257e79bfa64e14148974"
assert digest(source) == "970e64b20a3b86c67eb310a60d90d597dfa2758ebd998eb5ded446ba90902133"
assert digest(guard) == "1f8fb553a0932223530d7adda314214e39944282609b8aec7b210651a2897ee5"
assert original == (ROOT / "resume2-counting/KernelLiftCounting.lean").read_bytes()
assert guard == (EVIDENCE / "guard.lean").read_bytes()
assert original.count(b"Subgroup.closure_le.mpr") == 4
assert original.count(b"(le_sup_left hker) (le_sup_right hl)") == 1
assert source == original.replace(
    b"Subgroup.closure_le.mpr", b"(Subgroup.closure_le _).mpr"
).replace(
    b"(le_sup_left hker) (le_sup_right hl)",
    b"(Subgroup.mem_sup_left hker) (Subgroup.mem_sup_right hl)",
)


def headers(raw):
    return re.findall(r"(?ms)^theorem\s+([A-Za-z_][A-Za-z0-9_']*)\b(.*?)\s:=", raw.decode())


def normalize(text):
    return "".join(text.replace("_root_.BoundedOrbitCounting.", "").split())


oh, sh, gh = headers(original), headers(source), headers(guard)
assert oh == sh
assert len(sh) == len(gh) == 12
assert [x[0] for x in sh] == [x[0] for x in gh]
for s, g in zip(sh, gh):
    assert normalize(s[1]) == normalize(g[1])
diff = "".join(difflib.unified_diff(
    original.decode().splitlines(True), source.decode().splitlines(True),
    fromfile="original/KernelLiftCounting.lean", tofile="repaired/KernelLiftCounting.lean"))
assert diff == (REPAIR / "REPAIR.diff").read_text()

policy = ROOT / "resume2-ci-repair-chain/inputs/adapter.policy.snapshot.py"
assert digest(policy.read_bytes()) == "e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf"
adapter = runpy.run_path(str(policy), run_name="independent_kernel_repair_policy_check")
adapter["check_source_policy"](source, "source")
adapter["check_source_policy"](guard, "guard")
assert len(source) <= adapter["MAX_SOURCE_BYTES"]
assert len(guard) <= adapter["MAX_GUARD_BYTES"]

log = (EVIDENCE / "compile.log").read_text()
assert len(re.findall(r"(?m)^.*\.lean:\d+:\d+: error", log)) == 10
assert log.count("error: Function expected at") == 2
assert log.count("Unknown constant `Subgroup.closure_le.mpr`") == 4
assert log.count("error: No goals to be solved") == 4
invocation = json.loads((EVIDENCE / "invocation.json").read_text())
assert invocation["exit_code"] == 1 and not invocation["timed_out"]
requests = {
    "resume2-container-request/request.json": "4ac503295b4aa3c91bc66b24b78b1046ff3cb69acd6f55a161ae50a0b6e43999",
    "resume2-structural-request/request.json": "c7460606bc59377efcd0c474114095d6262da53cf8c68ebf142b1f0f65e9be2e",
}
for path, expected in requests.items():
    assert digest((ROOT / path).read_bytes()) == expected

result = {
    "status": "pass_exact_repair_guard_and_policy_checks_only",
    "repair_compiled": False, "repair_kernel_checked": False,
    "repair_actual_axioms_checked": False,
    "source_changes_exhaustive": {"closure_explicit_subgroup": 4, "sup_membership": 2},
    "all_12_theorem_headers_unchanged": True,
    "all_12_guard_headers_match_normalized": True,
    "guard_bytes_unchanged": True,
    "original_source_bytes_unchanged": True,
    "original_compiler_exit_code": 1,
    "observed_diagnostics": {"originating": 6, "cascading_no_goals": 4},
    "pure_lexical_policy_preflight": "pass",
    "policy_snapshot_is_actual_ci_adapter_identity": False,
    "existing_requests_unchanged": requests,
    "declarations": ["BoundedOrbitCounting." + x[0] for x in sh],
    "files": [info(p) for p in [
        REPAIR / "KernelLiftCounting.lean", REPAIR / "KernelLiftCounting.guard.lean",
        REPAIR / "REPAIR.diff", EVIDENCE / "source.lean", EVIDENCE / "guard.lean",
        EVIDENCE / "compile.log", EVIDENCE / "invocation.json", policy,
    ]],
}
(HERE / "BYTE_AND_POLICY_CHECK.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps({"status": result["status"], "public_theorems": 12,
                  "source_sha256": digest(source), "guard_sha256": digest(guard)}, indent=2))
