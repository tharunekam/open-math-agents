"""Independent exact arithmetic and byte-policy checks; never a Lean compilation."""
from pathlib import Path
from fractions import Fraction
from math import comb
import hashlib, importlib.util, json, re

ROOT = Path(__file__).resolve().parents[1]
OUT = Path(__file__).resolve().parent

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def info(path):
    raw = (ROOT / path).read_bytes()
    return {
        "path": path, "bytes": len(raw), "sha256": sha(raw),
        "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    }

def binomial_coefficients(shift, degree):
    return [comb(degree, j) * shift**(degree-j) for j in range(degree+1)]

base_path = "resume2-counting/CoarseContainerArithmetic.lean"
extension_path = "resume2-large-orbit-arithmetic/LargeOrbitCostExtension.lean"
source_path = "resume2-large-orbit-arithmetic/LargeOrbitCostArithmetic.lean"
adapter_path = "resume2-helper-request/adapter/verify.py"
expected = {
    base_path: "bace6dc2d66c8eb36c1092710da7f474c377baa53625ea05b6ad4864ac116652",
    extension_path: "452750fc9c1f179feb81496dcb8bc6c00e68e15a0dcfe8430f6753a8d88dd78b",
    source_path: "3dc635abb78f49aaf8d03acd3ef3307668f1a228068abb1cc431a99f62dc06f6",
    adapter_path: "e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf"
}
for path, value in expected.items():
    assert info(path)["sha256"] == value, path
base = (ROOT/base_path).read_bytes()
extension = (ROOT/extension_path).read_bytes()
source = (ROOT/source_path).read_bytes()
assert source == base + b"\n" + extension
assert source.count(base) == 1

spec = importlib.util.spec_from_file_location("review_existing_helper_adapter", ROOT/adapter_path)
adapter = importlib.util.module_from_spec(spec)
spec.loader.exec_module(adapter)
adapter.check_source_policy(source, "source")
names = re.findall(r"^theorem\s+([A-Za-z0-9_]+)", extension.decode(), re.M)
assert len(names) == 9
assert len(re.findall(r"^theorem\s+", source.decode(), re.M)) == 15

# Expand (t+3)^4 - (t+4)^3 independently, in ascending powers of t.
a = binomial_coefficients(3,4)
b = binomial_coefficients(4,3) + [0]
difference = [x-y for x,y in zip(a,b)]
assert difference == [17,60,42,11,1]
assert all(x >= 0 for x in difference)
base_cases = [
    {"m": m, "cubic": (m+1)**3, "bound": 64*2**(m-1)}
    for m in (1,2)
]
assert all(row["cubic"] <= row["bound"] for row in base_cases)

# Rational coefficient identities used in the real inequalities.
relative_slack = [Fraction(0), Fraction(-1), Fraction(9,16)]
assert relative_slack == [Fraction(0), Fraction(-16,16), Fraction(9,16)]
assert Fraction(9*2-16) >= 0
assert Fraction(64) + Fraction(256*3,4) == 256
assert 8192**2 == 67108864
assert 32*256 == 8192
assert 67108864 == (32*256)**2

checks = {
    "status": "independent_exact_arithmetic_and_source_policy_only",
    "source": info(source_path),
    "extension": info(extension_path),
    "preserved_base": {
        **info(base_path), "occurrences": 1,
        "assembly": "exact_base_bytes + one_newline + exact_extension_bytes"
    },
    "adapter": {**info(adapter_path), "policy_result": "pass"},
    "new_theorem_count": 9,
    "total_public_theorem_count": 15,
    "new_declarations": ["LargeOrbitCostArithmetic."+name for name in names],
    "exact_arithmetic": {
        "cubic_base_cases": base_cases,
        "fourth_minus_cubic_coefficients_ascending": difference,
        "relative_square_slack": "r*(9*r-16)/16",
        "smallest_allowed_degree_relative_numerator": 2*(9*2-16),
        "recurrence_constant": "64 + 256*(3/4) = 256",
        "square_root_argument": 67108864,
        "nonnegative_square_root": 8192,
        "tuple_budget_factor": 32,
        "identities_passed": True
    },
    "source_changed": False,
    "compilation_run": False,
    "kernel_acceptance_observed": False,
    "axiom_reports_observed": False,
    "external_mutation": False
}
(OUT/"BYTE_AND_ARITHMETIC_CHECKS.json").write_text(json.dumps(checks,indent=2)+"\n")
print(json.dumps({"source":checks["source"],"new_theorems":len(names),"checks_sha256":sha((OUT/"BYTE_AND_ARITHMETIC_CHECKS.json").read_bytes()),"status":checks["status"]},indent=2))
