#!/usr/bin/env python3
"""Generate the existing finite A338686 H1 certificate reproducibly.

Every tuple is checked using exact natural-number arithmetic. The quotient z^2/7
is floor division, with a Euclidean quotient/remainder recorded for independent
review. This script does not replace Lean compilation or the official axiom audit.
"""

import hashlib
import itertools
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
TARGET = "oeis-a338686.R1.H1"
BASE_COMMIT = "bd52a2fbaba43da1b990159816cfa1637ca36f15"
SOURCE_PINS = {
    "reductions/oeis-a338686.R1.lean": "54a2796d66575e4f0744bc6e41a3844321eb8850",
    "statements/oeis-a338686.lean": "218856d4087550b5615b4f3b034e5e771f9966cd",
}


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def write_json(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def main():
    sources = []
    for path, expected_blob in SOURCE_PINS.items():
        data = (ROOT / "sources" / path).read_bytes()
        assert git_blob(data) == expected_blob, f"source identity mismatch: {path}"
        sources.append({
            "path": path,
            "commit": BASE_COMMIT,
            "git_blob_sha1": expected_blob,
            "sha256": hashlib.sha256(data).hexdigest(),
            "bytes": len(data),
        })

    # These small search boxes find witnesses; no exhaustive classification of
    # all possible representations is needed for the existential statement.
    table = {}
    for x, y, z in itertools.product(range(3), range(1, 15), range(2, 38)):
        value = x**5 + y**2 + z**2 // 7
        table.setdefault(value, (x, y, z))

    rows = []
    for n in range(1, 201):
        witness = table.get(n)
        assert witness is not None, f"no witness for n={n}"
        x, y, z = witness
        assert all(isinstance(v, int) and v >= 0 for v in witness)
        assert y >= 1 and z >= 2
        quotient, remainder = divmod(z**2, 7)
        assert z**2 == 7 * quotient + remainder and 0 <= remainder < 7
        assert x**5 + y**2 + quotient == n
        rows.append({
            "n": n,
            "witness": list(witness),
            "division": {
                "numerator": z**2,
                "divisor": 7,
                "quotient": quotient,
                "remainder": remainder,
            },
        })

    preamble = """import OMAReductions.R_oeis_a338686_R1

/- Explicit witnesses for the existing finite range 1 <= n <= 200.
   Natural-number division retains the floor in z^2 / 7.
   Every tuple satisfies y >= 1 and z >= 2, checked with ordinary norm_num.
   This proves H1 only; the n > 200 step and full conjecture remain separate. -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a338686_R1.H1 := by
  intro n hn hpos
  have hlow : 1 ≤ n := hpos
  interval_cases n
"""
    proof = preamble + "".join(
        "  · exact ⟨" + ", ".join(str(v) for v in row["witness"])
        + ", by norm_num⟩\n" for row in rows
    )
    proof_dir = ROOT / "proofs"
    proof_dir.mkdir(exist_ok=True)
    proof_path = proof_dir / (TARGET + ".lean")
    proof_path.write_text(proof, encoding="utf-8")
    proof_data = proof_path.read_bytes()

    witness_path = ROOT / (TARGET + ".witnesses.json")
    write_json(witness_path, {
        "target": TARGET,
        "base_commit": BASE_COMMIT,
        "formula": "x^5 + y^2 + floor(z^2 / 7) = n",
        "domain": {"n_min": 1, "n_max": 200, "x_min": 0, "y_min": 1, "z_min": 2},
        "witnesses": rows,
    })
    metadata_path = ROOT / (TARGET + ".metadata.json")
    write_json(metadata_path, {
        "schema_version": 1,
        "repository": "tharunekam/open-math-agents",
        "target": TARGET,
        "intended_worker": "w01",
        "base_commit": BASE_COMMIT,
        "sources": sources,
        "proof": {
            "path": "proofs/" + proof_path.name,
            "sha256": hashlib.sha256(proof_data).hexdigest(),
            "git_blob_sha1": git_blob(proof_data),
            "bytes": len(proof_data),
        },
        "witnesses": {
            "file": witness_path.name,
            "count": len(rows),
            "sha256": hashlib.sha256(witness_path.read_bytes()).hexdigest(),
        },
        "generator": {
            "file": Path(__file__).name,
            "sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            "enumeration_order": "lexicographic (x,y,z)",
            "inclusive_search_intervals": [[0, 2], [1, 14], [2, 37]],
        },
        "validation": {
            "author_integer_equations_checked": 200,
            "author_lower_bounds_checked": 400,
            "author_euclidean_division_certificates_checked": 200,
            "independent_review": "pending",
            "official_kernel_compilation": "pending",
            "official_axiom_audit": "pending",
        },
        "scope": "Existing H1 obligation only. No claim about n > 200, the full conjecture, or a new empirical verification range.",
        "literature": {
            "primary_source": "https://oeis.org/A338686",
            "prior_empirical_range_reported_by_source": "n <= 2000000000",
        },
    })
    print(json.dumps({
        "target": TARGET,
        "proof_path": str(proof_path),
        "proof_sha256": hashlib.sha256(proof_data).hexdigest(),
        "proof_git_blob_sha1": git_blob(proof_data),
        "proof_bytes": len(proof_data),
        "cases": len(rows),
        "metadata_path": str(metadata_path),
    }))


if __name__ == "__main__":
    main()
