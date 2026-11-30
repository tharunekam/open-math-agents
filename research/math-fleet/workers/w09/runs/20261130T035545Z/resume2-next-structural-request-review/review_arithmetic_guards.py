#!/usr/bin/env python3
"""Independent exact-type/byte review of nine existing arithmetic guards."""
from pathlib import Path
import datetime
import hashlib
import importlib.util
import json
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


source_path = ROOT / "resume2-large-orbit-arithmetic/LargeOrbitCostArithmetic.lean"
extension_path = ROOT / "resume2-large-orbit-arithmetic/LargeOrbitCostExtension.lean"
guard_path = ROOT / "resume2-next-structural-request/guards/LargeOrbitCostArithmetic.guard.lean"
prior_path = ROOT / "resume2-large-orbit-arithmetic-review/REVIEW.json"
source, extension, guard, prior = (p.read_bytes() for p in
    (source_path, extension_path, guard_path, prior_path))
assert digest(source) == "3dc635abb78f49aaf8d03acd3ef3307668f1a228068abb1cc431a99f62dc06f6"
assert digest(extension) == "452750fc9c1f179feb81496dcb8bc6c00e68e15a0dcfe8430f6753a8d88dd78b"
assert digest(prior) == "7b1d1c1969dfb92a697f9f81e7b0604e40ed57995118db7d08853f774654f6f3"
assert source.count(extension) == 1


def headers(raw):
    result = {}
    text = raw.decode()
    for match in re.finditer(r"^theorem\s+([A-Za-z0-9_]+)\b", text, re.M):
        name = match.group(1)
        end = text.index(":=", match.end())
        assert name not in result
        result[name] = re.sub(r"\s+", " ", text[match.start():end]).strip()
    return result


source_headers, new_headers, guard_headers = map(headers, (source, extension, guard))
assert len(new_headers) == len(guard_headers) == 9
assert list(new_headers) == list(guard_headers)
assert all(source_headers[n] == new_headers[n] == guard_headers[n] for n in new_headers)
names = list(new_headers)
references = re.findall(rb"_root_\.LargeOrbitCostArithmetic\.([A-Za-z0-9_]+)", guard)
assert [n.decode() for n in references] == names
assert not re.search(rb"^\s*(?:variable|variables|def|instance|import)\b", guard, re.M)

adapter_path = ROOT / "resume2-helper-request/adapter/verify.py"
assert digest(adapter_path.read_bytes()) == "e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf"
spec = importlib.util.spec_from_file_location("arithmetic_guard_adapter", adapter_path)
adapter = importlib.util.module_from_spec(spec)
spec.loader.exec_module(adapter)
adapter.check_source_policy(source, "source")
adapter.check_source_policy(guard, "guard")
pairs = [{"name": "LargeOrbitCostArithmetic." + n,
          "guard_name": "OMA.Research.LargeOrbitCostArithmetic.Guards." + n} for n in names]
assembled, audit = adapter.assembled_bytes({"declarations": pairs}, source, guard)
assert audit.count(b"#print axioms ") == 18
manual_checks = [
    "The nine theorem headers match the exact frozen source after whitespace normalization, with no hidden section variables or omitted premises.",
    "All nine source references are explicitly root-qualified and select the intended declarations once each; their explicit application arguments follow the source binder order.",
    "The cubic guard retains natural m and its lower bound 1 <= m, including the small base cases.",
    "The dyadic primitive-cost guard preserves the natural m/r inputs, natural predecessor exponent, coercions into the reals, and the real x <= m premise; it adds no x >= 0 premise.",
    "The small-relative-square-root guard keeps real r and x, r >= 2 and 1+x <= r; the square-root product guard separately keeps x >= 0 and y >= 1.",
    "The generic 256 recurrence preserves all six real parameters and all seven displayed inequalities; neither a nor r is silently constrained to be nonnegative.",
    "The specialized dyadic recurrence retains both real logarithm-surrogate bounds x <= m and 1+x <= r, and the full multiplication-form cost premise.",
    "The primitive bound keeps natural k and its m*(m+1) budget, with no extra positivity requirement on the real x.",
    "The threshold guard fixes exactly sqrt(67108864)=8192; the tuple-budget guard retains natural k/n, the real casted cost premise, and conclusion 32*k <= n, including n=0.",
    "No guard introduces an induced-module estimate, a group-generation premise or conclusion, a solved H2 claim, a new import, or an executable directive.",
]
report = {
    "repository": "tharunekam/open-math-agents",
    "reviewed_at": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "reviewer": "/root/live_proof_review",
    "guard_author": "/root",
    "independent": True,
    "verdict": "pass_exact_type_guard_and_source_review_only",
    "source": {"path": str(source_path.relative_to(ROOT)), "sha256": digest(source),
               "bytes": len(source)},
    "source_extension": {"path": str(extension_path.relative_to(ROOT)),
                         "sha256": digest(extension)},
    "guard": {"path": str(guard_path.relative_to(ROOT)), "sha256": digest(guard),
              "git_blob": hashlib.sha1(f"blob {len(guard)}\0".encode() + guard).hexdigest(),
              "bytes": len(guard)},
    "prior_independent_mathematics_review": {"path": str(prior_path.relative_to(ROOT)),
                                           "sha256": digest(prior)},
    "declaration_pairs": pairs,
    "pair_count": 9,
    "expected_actual_axiom_reports": 18,
    "all_nine_normalized_headers_exact": True,
    "all_nine_root_qualified_source_references_exact": True,
    "source_and_guard_policy": "pass_unchanged_adapter",
    "assembled_sha256": digest(assembled),
    "audit_suffix_sha256": digest(audit),
    "audit_suffix_bytes": len(audit),
    "manual_checks": manual_checks,
    "corrections_requested": [],
    "review_script_sha256": digest(Path(__file__).read_bytes()),
    "guard_or_source_edited": False,
    "request_created_or_modified": False,
    "compiler_executed": False,
    "kernel_checked": False,
    "actual_axiom_reports_observed": False,
    "remaining_gates": [
        "Bind immutable source and guard commits when preparing the authorized request.",
        "Compile with the unchanged pinned verifier and inspect all actual selected axiom reports.",
    ],
}
output = HERE / "ARITHMETIC_GUARD_REVIEW.json"
output.write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps({"review_sha256": digest(output.read_bytes()),
                  "guard_sha256": digest(guard), "assembled_sha256": digest(assembled),
                  "pairs": 9, "expected_reports": 18, "compiler_executed": False}))
