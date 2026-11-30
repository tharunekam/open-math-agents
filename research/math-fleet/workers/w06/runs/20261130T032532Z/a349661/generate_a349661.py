#!/usr/bin/env python3
"""Build an explicit-witness Lean proof of the existing A349661 finite leaf.

This certifies only 1 <= n <= 200. It is not a proof of the parent conjecture.
No search or trusted native computation is used by the generated Lean proof.
"""
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parent
TARGET = "oeis-a349661.R1.H1"


def witnesses():
    result = {}
    for x in range(4):
        for y in range(15):
            for z in range(21):
                for w in range(5):
                    total = 2*x**4 + 2*y**2 + z**2 + 4**w
                    if total % 2 == 0 and 0 < total <= 400:
                        result.setdefault(total // 2, (x, y, z, w))
    assert set(result) == set(range(1, 201))
    for n, (x, y, z, w) in result.items():
        assert 2*x**4 + 2*y**2 + z**2 + 4**w == 2*n
    return result


def main():
    cert = witnesses()
    lines = [
        "import OMAReductions.R_oeis_a349661_R1",
        "",
        "/- A formal proof of the existing finite-range reduction step for A349661.",
        "   Every positive n at most 200 receives explicit nonnegative witnesses.",
        "   Each displayed equation is checked by Lean's ordinary kernel through norm_num.",
        "   The all-n parent conjecture remains outside the scope of this file. -/",
        "",
        "set_option maxRecDepth 4096 in",
        "set_option maxHeartbeats 2000000 in",
        "theorem OMA.solution : OMA.R_oeis_a349661_R1.H1 := by",
        "  intro n hn hpos",
        "  have hlow : 1 ≤ n := hpos",
        "  interval_cases n",
    ]
    for n in range(1, 201):
        x, y, z, w = cert[n]
        lines.append(f"  · exact ⟨{x}, {y}, {z}, {w}, by norm_num⟩")
    proof = "\n".join(lines) + "\n"
    path = ROOT / (TARGET + ".lean")
    path.write_text(proof)
    certificate = {
        "target": TARGET,
        "bound": 200,
        "witnesses": {str(n): cert[n] for n in range(1, 201)},
    }
    (ROOT / "a349661-witnesses.json").write_text(json.dumps(certificate, indent=2) + "\n")
    report = {
        "target": TARGET,
        "scope": "existing finite catalog leaf, 1 <= n <= 200; not the parent conjecture",
        "proof_sha256": hashlib.sha256(proof.encode()).hexdigest(),
        "proof_bytes": len(proof.encode()),
        "equations_independently_evaluated_in_python": 200,
        "missing_cases": [],
        "lean_status": "not_run",
        "official_checker_status": "not_run",
        "method": "200 explicit existential witnesses, interval_cases, ordinary norm_num proof terms",
    }
    (ROOT / "PRECHECK.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
