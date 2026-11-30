#!/usr/bin/env python3
"""Exact original-Python differential checks; no remote operations or old-file edits."""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction
import copy
import importlib.util
import json
import math
import random
import struct
import subprocess
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
OLD = HERE.parent / "adapter" / "coordinator_worker.js"
REVIEW = HERE.parent / "review"
ORACLE = REVIEW / "fixtures" / "reference_coordination.py"
ADAPTER = HERE / "coordinator_worker.js"
OLD_SHA = "8092f0bc5a5ed29cf083120fa4d876b712c3f1d60ac9facb5a5d7f1b43f9f622"
ORACLE_SHA = "d21d46667e89f98fc6fae5f2087e22f2c9a054f23297db30f096148efe0a1af0"
assert sha256(OLD.read_bytes()).hexdigest() == OLD_SHA
assert sha256(ORACLE.read_bytes()).hexdigest() == ORACLE_SHA
spec = importlib.util.spec_from_file_location("original_coordinator_float_oracle", ORACLE)
oracle = importlib.util.module_from_spec(spec)
spec.loader.exec_module(oracle)

# Reuse the original fixed cases without rewriting the original runner or fixtures.
old_cases = json.loads((REVIEW / "fixtures" / "cases.json").read_text())
old_golden = json.loads((REVIEW / "fixtures" / "python-golden.json").read_text())
old_proc = subprocess.run(
    ["node", str(REVIEW / "run_js_cases.cjs"), str(ADAPTER),
     str(REVIEW / "fixtures" / "cases.json")],
    check=True, capture_output=True, text=True, timeout=180)
old_actual = json.loads(old_proc.stdout)["results"]
failures = []
changed_expectations = []
for case, expected, actual in zip(old_cases, old_golden, old_actual, strict=True):
    assert case["id"] == expected["id"] == actual["id"]
    if case["id"] == "reject_fractional_retained_evidence":
        expected = {"expect": "accept", "value": oracle.plan(
            json.loads(case["raw"]), case["action"], case["blob"], case["head"])}
        changed_expectations.append(case["id"])
    if not actual["inputsUnchanged"]:
        failures.append({"group":"inherited", "id":case["id"], "reason":"input mutation"})
    elif expected["expect"] == "reject":
        if actual["ok"]:
            failures.append({"group":"inherited", "id":case["id"], "reason":"unexpected acceptance"})
    elif not actual["ok"] or actual["value"] != expected["value"]:
        failures.append({"group":"inherited", "id":case["id"], "reason":"oracle mismatch"})

numeric = []
numeric_expected = []
seen = set()


def add_number(raw, label):
    if raw in seen:
        return
    seen.add(raw)
    numeric.append({"raw":raw, "label":label})
    try:
        value = json.loads(raw)
        if type(value) is int:
            supported = abs(value) <= 9007199254740991
        else:
            supported = (type(value) is float and math.isfinite(value)
                         and not value.is_integer())
    except (ValueError, OverflowError):
        supported = False
    if supported:
        canonical = oracle.content(value)
        numeric_expected.append({"ok":True, "canonical":canonical,
            "digest":oracle.digest(value), "blob":oracle.git_blob_sha(canonical)})
    else:
        numeric_expected.append({"ok":False})


def from_bits(bits):
    return struct.unpack(">d", struct.pack(">Q", bits))[0]


def bits_of(value):
    return struct.unpack(">Q", struct.pack(">d", value))[0]


def add_bits(bits, label):
    value = from_bits(bits)
    if math.isfinite(value) and not value.is_integer():
        add_number(repr(value), label)
        add_number(repr(-value), label+" negative")


# All binary exponent regions which can contain a non-integral binary64 value,
# with power-of-two, midpoint-mantissa, and adjacent-significand boundaries.
mantissas = (0, 1, (1 << 51)-1, 1 << 51, (1 << 52)-2, (1 << 52)-1)
for exponent in range(1075):
    for mantissa in mantissas:
        add_bits((exponent << 52) | mantissa, "binary exponent/significand boundary")

# Decimal notation transitions and their immediate binary64 neighbours.
for exponent in range(-323, 16):
    value = float("1e" + str(exponent))
    bits = bits_of(value)
    for offset in (-1, 0, 1):
        if bits+offset > 0:
            add_bits(bits+offset, "decimal power and neighbour")

rng = random.Random(0xA086811)
for _ in range(2048):
    add_bits(rng.randrange(1, 0x4330000000000000), "seeded binary64 coverage")


def exact_decimal(value):
    # Every denominator here is a power of two, so this is an exact terminating
    # decimal without Decimal-context rounding.
    numerator, denominator = value.numerator, value.denominator
    sign = "-" if numerator < 0 else ""
    numerator = abs(numerator)
    places = denominator.bit_length()-1
    assert denominator == 1 << places
    digits = str(numerator * 5**places).rjust(places+1, "0")
    return sign + (digits if places == 0 else digits[:-places]+"."+digits[-places:])


# Exact midpoint spellings exercise input conversion and both nearest-even
# endpoint parities; adjacent exact decimal perturbations bracket each midpoint.
directed = [1, 2, 0x000fffffffffffff, 0x0010000000000000,
            bits_of(0.1), bits_of(0.5), bits_of(1.5),
            bits_of(1800.307), bits_of(1460.627)]
for bits in directed:
    midpoint = (Fraction.from_float(from_bits(bits)) +
                Fraction.from_float(from_bits(bits+1))) / 2
    decimal = exact_decimal(midpoint)
    add_number(decimal, "exact binary64 midpoint")
    places = max(1, len(decimal.split(".")[-1]) if "." in decimal else 1)
    epsilon = Fraction(1, 10**(places+1))
    for value in (midpoint-epsilon, midpoint+epsilon):
        # This denominator also has a power of five; use the known decimal scale.
        scale = 10**(places+1)
        scaled = value*scale
        assert scaled.denominator == 1
        digits = str(scaled.numerator).rjust(places+2, "0")
        add_number(digits[:-(places+1)]+"."+digits[-(places+1):],
                   "adjacent decimal around midpoint")

for raw in [
    "1800.307", "1460.627", "18.00307e2", "1460627E-3", "-1800.307",
    "1.5", "0.1", "1e-4", "1e-5", "1e-6", "5e-324",
    "2.2250738585072014e-308", "4503599627370495.5",
    "0", "-0", "9007199254740991", "-9007199254740991",
    "9007199254740992", "-9007199254740992", "1.0", "-1.0",
    "0.0", "-0.0", "0e0", "-0e0", "1e0", "1e20", "1e308",
    "1e309", "-1e309", "1e-9999", "-1e-9999", "NaN", "Infinity",
    "-Infinity", "01", "+1", ".1", "1.", "1e", "1e+", "--1",
    "1.00000000000000011102230246251565404236316680908203125",
    "0.84551240822557006", "2.98023223876953125e-8",
]:
    add_number(raw, "directed acceptance/rejection")

plans = []
plan_expected = []
T0 = "2026-11-30T12:00:00.123456Z"
HEAD = "c"*40
initial = oracle.initial_state(T0, ready=True)
initial["float_metadata"] = {
    "duration_seconds":1800.307, "elapsed_seconds":1460.627,
    "nested":[1.5, -0.00001, 5e-324, {"small":2.2250738585072014e-308}],
    "unicode":"é 🧮", "maximum_nonintegral":4503599627370495.5,
}


def plan_case(state, action, label, raw=None, reject=False):
    raw = oracle.content(state) if raw is None else raw
    blob = oracle.git_blob_sha(raw)
    item = {"method":"plan", "raw":raw, "action":action,
            "blob":blob, "head":HEAD, "label":label}
    plans.append(item)
    if reject:
        plan_expected.append({"ok":False})
        return None
    try:
        value = oracle.plan(json.loads(raw), json.loads(action) if isinstance(action,str) else action,
                            blob, HEAD)
        plan_expected.append({"ok":True, "value":value})
        return value
    except Exception:
        plan_expected.append({"ok":False})
        return None


action = {"op":"acquire", "now":T0, "worker":"w03", "run_id":"float-support-local-test",
          "target":None}
proposal = plan_case(initial, action, "metadata-carrying acquire")
acquired = proposal["proposed_state"]
heartbeat = {**action, "op":"heartbeat", "worker_generation":1,
             "now":"2026-11-30T12:10:00.123456Z"}
plan_case(acquired, heartbeat, "metadata-carrying heartbeat")
plan_case(acquired, {**heartbeat, "op":"finish", "reason":"local exact test"},
          "metadata-carrying finish")
raw = oracle.content(initial)
plans.append({"method":"verify", "raw":raw, "proposal":proposal,
    "blob":oracle.git_blob_sha(raw), "head":HEAD, "label":"metadata-carrying verify"})
plan_expected.append({"ok":True, "value":oracle.verify_proposal(
    proposal, initial, oracle.git_blob_sha(raw), HEAD)})
for label, mutate in [
    ("float evidence tamper", lambda p:p["proposed_state"]["float_metadata"].update(duration_seconds=1800.308)),
    ("stale branch", lambda p:p["requires"].update(branch_head_sha="d"*40)),
    ("content tamper", lambda p:p.update(proposed_content=p["proposed_content"]+" ")),
]:
    changed = copy.deepcopy(proposal); mutate(changed)
    plans.append({"method":"verify", "raw":raw, "proposal":changed,
        "blob":oracle.git_blob_sha(raw), "head":HEAD, "label":label})
    plan_expected.append({"ok":False})
for label, mutate in [
    ("fractional revision", lambda s:s.update(revision=1.5)),
    ("fractional worker generation", lambda s:s["workers"]["w03"].update(generation=1.5)),
    ("fractional schema", lambda s:s.update(schema_version=1.5)),
    ("fractional config", lambda s:s["config"].update(worker_count=10.5)),
]:
    state = copy.deepcopy(initial); mutate(state)
    plan_case(state, action, label, reject=True)
plan_case(acquired, {**heartbeat, "worker_generation":1.5}, "fractional fence", reject=True)
for token in ("0.0", "0e0", "-0.0"):
    plan_case(initial, action, "integral float revision "+token,
              raw=raw.replace('"revision": 0', '"revision": '+token, 1), reject=True)
plan_case(initial, {**action, "evidence":1.5}, "unsupported evidence action field", reject=True)

# Read-only use of the already captured actual fractional registry. No identifiers
# or registry body are copied to result files. This is an offline calculation.
actual_path = HERE.parent / "python-fallback" / "CONTROL.snapshot.json"
actual_binding = None
if actual_path.exists():
    actual_bytes = actual_path.read_bytes()
    actual = json.loads(actual_bytes)
    actual_binding = {"sha256":sha256(actual_bytes).hexdigest(),
                      "git_blob":oracle.git_blob_sha(actual_bytes.decode())}
    plan_case(actual, {**action, "now":actual["updated_at"]},
              "actual fractional snapshot offline plan", raw=actual_bytes.decode())

packet = {"numeric":numeric, "plans":plans}
proc = subprocess.run(["node", str(HERE/"run_float_cases.cjs"), str(ADAPTER)],
    input=json.dumps(packet, ensure_ascii=True), text=True, capture_output=True,
    check=True, timeout=240)
observed = json.loads(proc.stdout)
for index, (expected, actual) in enumerate(zip(numeric_expected, observed["numeric"], strict=True)):
    if expected["ok"] != actual["ok"] or (expected["ok"] and actual != expected):
        failures.append({"group":"numeric", "index":index, "label":numeric[index]["label"],
                         "raw":numeric[index]["raw"], "expected":expected, "actual":actual})
for item, expected, actual in zip(plans, plan_expected, observed["plans"], strict=True):
    if not actual["inputsUnchanged"] or expected["ok"] != actual["ok"] or (
            expected["ok"] and expected["value"] != actual["value"]):
        failures.append({"group":"plan", "label":item["label"], "reason":"parity/rejection/nonmutation failure"})
if not all(observed["special"]):
    failures.append({"group":"special", "reason":"unsupported object/value accepted"})
if observed["primitiveZero"] != {"canonical":'{\n  "x": 0\n}\n', "inputStillNegativeZero":True}:
    failures.append({"group":"primitive-zero", "reason":"inherited integer-zero handling changed"})

# Bind guard-bearing regions to old source byte-for-byte.
old_source, new_source = OLD.read_text(), ADAPTER.read_text()
guard_suffix = "  function daysBeforeYear(year) {"
assert old_source[old_source.index(guard_suffix):] == new_source[new_source.index(guard_suffix):]
assert sha256(OLD.read_bytes()).hexdigest() == OLD_SHA
result = {
    "status":"PASS" if not failures else "FAIL",
    "adapter_sha256":sha256(ADAPTER.read_bytes()).hexdigest(),
    "original_adapter_sha256":OLD_SHA, "python_oracle_sha256":ORACLE_SHA,
    "python_version":sys.version.split()[0],
    "inherited_cases":len(old_cases),
    "intentional_inherited_expectation_changes":changed_expectations,
    "numeric_cases":len(numeric),
    "accepted_numeric_cases":sum(e["ok"] for e in numeric_expected),
    "rejected_numeric_cases":sum(not e["ok"] for e in numeric_expected),
    "focused_plan_cases":len(plans), "unsupported_object_cases":len(observed["special"]),
    "primitive_negative_zero_normalization_preserved":True,
    "guard_bearing_suffix_byte_identical":True,
    "actual_snapshot_binding":actual_binding,
    "capabilities":observed["capabilities"],
    "test_packet_sha256":sha256(json.dumps(packet, ensure_ascii=True, sort_keys=True).encode()).hexdigest(),
    "failed":len(failures), "failures":failures[:20],
    "scope":"Finite non-integral binary64 floats only; original safe integer domain retained.",
    "no_remote_writes":True, "old_sources_fixtures_and_control_unchanged":True,
    "limitations":["Finite tests do not exhaust all binary64 bit patterns.",
                   "Node VM is not a native functions.exec execution.",
                   "No live lease mutation or transport/CAS race was performed."],
}
(HERE/"FLOAT_TEST_RESULT.json").write_text(json.dumps(result, indent=2)+"\n")
print(json.dumps({k:result[k] for k in ("status","inherited_cases","numeric_cases",
    "focused_plan_cases","failed","failures")}, indent=2))
raise SystemExit(bool(failures))
