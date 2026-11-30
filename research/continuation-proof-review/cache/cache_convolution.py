"""Candidate-only rewrite of the authenticated four-bit Green14 search.

The mathematical action guards and every proof target remain unchanged.  The
cached field is only search guidance, never an assumption of soundness.  Lean
has not yet checked the rewritten source; Python checks are not proof evidence.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
from pathlib import Path
import random
import re


KNOWN_INPUTS = {
    "0583f8a128976e31e04cd0ec87d10dd3a0501f055168cb190b0ed7afc75afee2": "optimized-full",
    "229b66c3166b56e5b767acf7245fe1a695badfc949843c4f01652243bf029402": "optimized-cut82-probe",
    "431cf41d2a49c014d4b383deba3405da85449ea1a325657a3af89aca225928e6": "terminal2044",
}


def digest(data: bytes) -> str:
    return sha256(data).hexdigest()


def once(source: str, old: str, new: str) -> str:
    assert source.count(old) == 1, (old[:100], source.count(old))
    return source.replace(old, new)


def transform(source: str) -> str:
    assert "private def stride : Nat := 4\n" in source
    assert "cachedCounts" not in source
    kernel = re.search(r"^private def kernel : Nat := 0x[0-9a-f]+\n\n", source, re.M)
    assert kernel
    source = once(source, kernel[0], "")
    source = once(source, "private def erase (s : State)", kernel[0] + "private def erase (s : State)")
    source = once(source, "  oddHalf : Nat\n  deriving DecidableEq", "  oddHalf : Nat\n  cachedCounts : Nat\n  deriving DecidableEq")
    source = once(source,
        "  {s with candidates := s.candidates ^^^ (s.candidates &&& point p)}",
        "  {s with\n"
        "    candidates := s.candidates ^^^ (s.candidates &&& point p)\n"
        "    cachedCounts := if s.candidates &&& point p = 0 then s.cachedCounts\n"
        "      else s.cachedCounts - (kernel <<< (stride*p))}")
    source = once(source,
        "  let unavailable := avoid s p\n  ⟨(s.candidates ^^^ (s.candidates &&& unavailable)) ||| q,",
        "  let unavailable := avoid s p\n"
        "  let nextCandidates := (s.candidates ^^^ (s.candidates &&& unavailable)) ||| q\n"
        "  ⟨nextCandidates,")
    source = once(source,
        "   if p%2=1 then s.oddHalf ||| point (p/2) else s.oddHalf⟩",
        "   (if p%2=1 then s.oddHalf ||| point (p/2) else s.oddHalf),\n"
        "   nextCandidates * kernel⟩")
    source = once(source, "⟨blankMask, 0, 0, 0, 0, 0⟩", "⟨blankMask, 0, 0, 0, 0, 0, blankMask * kernel⟩")
    source = once(source, "⟨blankMask, 0,0,0,0,0⟩", "⟨blankMask, 0,0,0,0,0, blankMask * kernel⟩")
    return once(source, "  let counts := s.candidates * kernel\n", "  let counts := s.cachedCounts\n")


def arithmetic_checks(source: str) -> dict:
    """Compare the cached arithmetic with recomputation; this is not a Lean test."""
    kernel_match = re.search(r"^private def kernel : Nat := (0x[0-9a-f]+)$", source, re.M)
    blank_match = re.search(r"^private def blankMask : Nat := (0x[0-9a-f]+)$", source, re.M)
    assert kernel_match and blank_match
    kernel, blank = int(kernel_match[1], 16), int(blank_match[1], 16)
    rng = random.Random(20261130)
    masks = [0, blank, sum(1 << (4 * p) for p in range(218))]
    masks += [sum((rng.randrange(2) << (4 * p)) for p in range(218)) for _ in range(128)]
    count = 0
    for candidates in masks:
        before = candidates * kernel
        for p in range(218):
            point = 1 << (4 * p)
            after_candidates = candidates ^ (candidates & point)
            cached = before if candidates & point == 0 else before - (kernel << (4 * p))
            assert cached >= 0 and cached == after_candidates * kernel
            count += 1
    # Structural and literal checks bind the cache to the same original oracle.
    rails_match = re.search(r"^private def rails : Nat := (0x[0-9a-f]+)$", source, re.M)
    assert rails_match
    rails = int(rails_match[1], 16)
    slots = [(d - 1) * 218 + t * d for d in range(1, 16) for t in range(15)]
    assert kernel == sum(1 << (4 * q) for q in slots)
    keys = [(d - 1) * 218 + a + 14 * d for d in range(1, 16) for a in range(218 - 14 * d)]
    assert rails == sum(1 << (4 * q) for q in keys)
    return {"erase_equalities": count, "masks": len(masks), "positions_per_mask": 218,
            "kernel_bits": kernel.bit_length(), "largest_candidate_bits": 869,
            "row_count_slots": len(keys), "arithmetic_status": "passed",
            "lean_status": "not_run"}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--expected-sha256", required=True)
    parser.add_argument("--report", type=Path, required=True)
    args = parser.parse_args()
    original = args.source.read_bytes()
    assert digest(original) == args.expected_sha256
    assert args.expected_sha256 in KNOWN_INPUTS
    source = original.decode()
    rewritten = transform(source)
    checks = arithmetic_checks(source)
    assert source[source.index("private def HasRed"):source.index("private def selectRows")] == rewritten[rewritten.index("private def HasRed"):rewritten.index("private def selectRows")]
    for marker in ("private def fallback", "private def selectedRow"):
        assert marker in source and marker in rewritten
    # Only the initial-state witness gains an ignored cached field in the tail.
    old_tail = source[source.index("private def fallback"):]
    new_tail = rewritten[rewritten.index("private def fallback"):]
    assert old_tail.replace("⟨blankMask, 0,0,0,0,0⟩", "⟨blankMask, 0,0,0,0,0, blankMask * kernel⟩") == new_tail
    output = rewritten.encode()
    assert len(output) < 512 * 1024
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_bytes(output)
    report = {"schema": "green14-convolution-cache-candidate-v1",
              "input_kind": KNOWN_INPUTS[args.expected_sha256],
              "input": {"bytes": len(original), "sha256": digest(original)},
              "output": {"bytes": len(output), "sha256": digest(output)},
              "changes": ["Cache candidates * kernel in a new State field",
                          "Update cache by one shifted subtraction for erase",
                          "Recompute cache from nextCandidates for choose",
                          "Read cached count in unchanged row selector"],
              "unchanged": ["raw action guards", "action soundness proofs", "search recursion",
                            "hint data", "all endpoint and cut theorem statements", "kernel evaluation options"],
              "checks": checks, "kernel_verified": False, "official_acceptance": False,
              "remaining_risk": "Actual Lean elaboration and kernel resource use require a bounded diagnostic; added field could increase retained memory."}
    args.report.parent.mkdir(parents=True, exist_ok=True)
    args.report.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report))


if __name__ == "__main__":
    main()
