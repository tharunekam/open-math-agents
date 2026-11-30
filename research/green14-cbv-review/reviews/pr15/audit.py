#!/usr/bin/env python3
"""Independent integer audit of every explicit witness in PR15's exact blob."""
import hashlib
import json
import pathlib
import re

directory = pathlib.Path(__file__).resolve().parent
expected_blob_sha = "d747cfb6f582291d45b3d7c051d92129b3780813"
path = directory / "proof.lean"
raw = path.read_bytes()

def git_blob_sha(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()

# apply_patch may add one trailing newline; bind to the exact connector-reported blob.
if git_blob_sha(raw) != expected_blob_sha:
    assert raw.endswith(b"\n"), "unexpected source transfer"
    exact_raw = raw[:-1]
    assert git_blob_sha(exact_raw) == expected_blob_sha, "source differs from PR15 Git blob"
    raw = exact_raw
    path.write_bytes(raw)
source = raw.decode("utf-8")
assert git_blob_sha(raw) == expected_blob_sha
assert source.startswith("import OMAReductions.R_oeis_a343384_R1\n")
assert source.count("theorem ") == 1
assert "theorem OMA.solution : OMA.R_oeis_a343384_R1.H1 := by\n  intro n hmax\n  interval_cases n\n" in source
witness_lines = [line for line in source.splitlines() if line.startswith("  ·")]
assert len(witness_lines) == 1001, len(witness_lines)
pattern = re.compile(r"  · exact ⟨([0-9]+), ([0-9]+), ([0-9]+), ([0-9]+), by norm_num⟩")
results = []
for n, line in enumerate(witness_lines):
    match = pattern.fullmatch(line)
    assert match is not None, (n, line)
    a, b, c, d = map(int, match.groups())
    assert min(a, b, c, d) > 0, (n, a, b, c, d)
    terms = [a**3 // 3, b**3 // 4, c**3 // 5, d**6 // 6]
    assert sum(terms) == n, (n, a, b, c, d, terms)
    results.append({"n": n, "witness": [a, b, c, d], "terms": terms})

reduction = (directory / "reduction.lean").read_text()
exact_target = "def H1 : Prop := ∀ n : ℕ, n ≤ 1000 → ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a ^ 3 / 3 + b ^ 3 / 4 + c ^ 3 / 5 + d ^ 6 / 6 = n"
assert exact_target in reduction
assert "def H2 : Prop := ∀ n : ℕ, 1000 < n →" in reduction
statement = (directory / "statement.lean").read_text()
assert "∀ n : ℕ, ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧" in statement
assert "a ^ 3 / 3 + b ^ 3 / 4 + c ^ 3 / 5 + d ^ 6 / 6 = n" in statement

report = {
    "pr": "https://github.com/tharunekam/open-math-agents/pull/15",
    "head": "2a31c192e4305dd4cc2bc2fbdeb071a1fc12ebc1",
    "proof_git_blob_sha1": git_blob_sha(raw),
    "proof_sha256": hashlib.sha256(raw).hexdigest(),
    "proof_bytes": len(raw),
    "witness_count": len(results),
    "verified_range": {"first": 0, "last": 1000, "inclusive": True},
    "first_witness": results[0],
    "last_witness": results[-1],
    "minimum_witness_coordinate": min(min(r["witness"]) for r in results),
    "maximum_witness_coordinate": max(max(r["witness"]) for r in results),
    "scope": "Exact H1 only: natural n <= 1000, all four witness variables strictly positive, natural division = floor for these nonnegative terms.",
    "remaining": "H2 for n > 1000, and the unbounded parent conjecture, are not established by this proof.",
    "result": "All 1001 explicit witnesses independently verified using Python arbitrary-precision integer arithmetic.",
    "lean_kernel_note": "This audit is independent arithmetic verification, not a replacement for the official Lean compiler/axiom audit."
}
(directory / "report.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps(report, indent=2))

