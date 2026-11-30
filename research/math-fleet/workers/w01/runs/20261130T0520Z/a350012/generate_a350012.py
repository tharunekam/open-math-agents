#!/usr/bin/env python3
"""Reproduce the exact finite A350012 certificate with ordinary integer arithmetic.

This generates candidate Lean source, not a Lean acceptance verdict. The registered
H1 target covers positive n at most 200; H2 and the unrestricted conjecture remain
separate. The source and checker are not modified.
"""

import hashlib
import itertools
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
TARGET = "oeis-a350012.R1.H1"
SOURCE_COMMIT = "127ba4d24a4e46b35eb664a7ee10a3d6579cf554"
BASE_COMMIT = "bd52a2fbaba43da1b990159816cfa1637ca36f15"
PINNED_SOURCES = {
    "reductions/oeis-a350012.R1.lean": "2b23eed404b0b044eb8a894913222234756aa213",
    "statements/oeis-a350012.lean": "590d9b6a04b338a8ef7193478fedad1b17e6ee4c",
}


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def write_json(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def main():
    sources = []
    for path, expected_blob in PINNED_SOURCES.items():
        local = ROOT / "sources" / Path(path).name
        data = local.read_bytes()
        assert git_blob(data) == expected_blob, f"source identity mismatch: {path}"
        sources.append({
            "path": path,
            "commit": SOURCE_COMMIT,
            "git_blob_sha1": expected_blob,
            "sha256": hashlib.sha256(data).hexdigest(),
            "bytes": len(data),
        })

    # Exhaustively visit these small boxes in lexicographic tuple order. A found
    # tuple is sufficient; no completeness of the witness search is asserted.
    table = {}
    for x, y, z, w in itertools.product(range(3), range(15), range(21), range(5)):
        value = 8 * x**4 + 2 * y**2 + z**2 + 4**w
        table.setdefault(value, (x, y, z, w))

    rows = []
    for n in range(1, 201):
        witness = table.get(2 * n)
        assert witness is not None, f"no witness for n={n}"
        x, y, z, w = witness
        assert all(isinstance(v, int) and v >= 0 for v in witness)
        assert 8 * x**4 + 2 * y**2 + z**2 + 4**w == 2 * n
        rows.append({"n": n, "witness": list(witness)})

    preamble = """import OMAReductions.R_oeis_a350012_R1

/- Explicit natural-number witnesses for the existing finite range 1 <= n <= 200.
   Positivity excludes n = 0. Every displayed equation uses ordinary norm_num.
   This proves H1 only; the n > 200 step and full conjecture remain separate. -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a350012_R1.H1 := by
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
        "base": BASE_COMMIT,
        "formula": "8*x^4 + 2*y^2 + z^2 + 4^w = 2*n",
        "domain": {"n_min": 1, "n_max": 200, "coordinates": "natural numbers"},
        "witnesses": rows,
    })
    manifest_path = ROOT / (TARGET + ".metadata.json")
    write_json(manifest_path, {
        "schema_version": 1,
        "repository": "tharunekam/open-math-agents",
        "target": TARGET,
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
            "enumeration_order": "lexicographic (x,y,z,w)",
            "search_box_exclusive_bounds": [3, 15, 21, 5],
        },
        "coordination": {
            "control_commit": "63d9715a8b7807496854e8e69618d786fed4ebdb",
            "worker": "w01",
            "worker_generation": 7,
            "target_generation": 1,
            "run_id": "w01-exact-finite-20261130T0520Z",
        },
        "validation": {
            "generator_integer_equations_checked": 200,
            "independent_review": "pending",
            "official_kernel_compilation": "pending",
            "official_axiom_audit": "pending",
        },
        "scope": "Existing H1 obligation only. No claim about n > 200, the full conjecture, or a new empirical verification range.",
        "literature": {
            "primary_source": "https://oeis.org/A350012",
            "prior_empirical_range_reported_by_source": "n <= 1000000",
        },
    })
    print(json.dumps({
        "target": TARGET,
        "proof_path": str(proof_path),
        "proof_sha256": hashlib.sha256(proof_data).hexdigest(),
        "proof_git_blob_sha1": git_blob(proof_data),
        "proof_bytes": len(proof_data),
        "cases": len(rows),
        "metadata_path": str(manifest_path),
    }))


if __name__ == "__main__":
    main()
