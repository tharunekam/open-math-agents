#!/usr/bin/env python3
"""Assemble exact helper bodies into one reproducible Mathlib-only source."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parent
COMPONENTS = (
    ("ParityPairing.lean", "d3b204b9b6fe8c2dc2cc8b9c8ccea470d82c4c7bae80817f85807fbdce956442"),
    ("TruncatedCyclotomicPair.lean", "b29476ade4d3f05fb58bfce3676a2baf7c83e86b57f79d90efc262f26a5efd54"),
    ("DivisorPairing.lean", "73033d7932b0e57a21f5c098668b5f42f412087b5a863428511b36f7883780a2"),
)
IMPORT = b"import Mathlib\n"
HEADER = b"""import Mathlib

/-!
# Generic cyclotomic numerator parity: reproducible helper assembly

Pinned Mathlib: 0df444a360eaa60ab8c11dca51a86af692955474 (Lean v4.33.1).

This standalone source contains exact helper bodies followed by a new
integration proof. ASSEMBLY.json binds the original files and embedded byte
ranges. Each original import header is replaced by the single header above.
Historical status comments inside components describe their creation time.
The current assembly is a candidate pending its own hosted compiler check.

The conclusion concerns a general integer numerator. No primorial
specialization, rational normalization, or nonnegativity assertion is made.
-/
"""


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def main() -> None:
    assembled = bytearray(HEADER)
    records = []
    for name, expected in COMPONENTS:
        source_path = ROOT / "components" / name
        source = source_path.read_bytes()
        if sha256(source) != expected:
            raise SystemExit(f"Frozen component hash mismatch: {name}")
        if not source.startswith(IMPORT):
            raise SystemExit(f"Unexpected import header: {name}")
        body = source[len(IMPORT):]
        if not body.endswith(b"\n"):
            raise SystemExit(f"Missing final newline: {name}")
        assembled.extend(f"\n/- BEGIN component {name}; source SHA-256 {expected} -/\n".encode())
        start = len(assembled)
        first_line = assembled.count(b"\n") + 1
        assembled.extend(body)
        end = len(assembled)
        records.append({
            "component": name,
            "source_path": f"components/{name}",
            "source_bytes": len(source),
            "source_sha256": expected,
            "removed_prefix_utf8": IMPORT.decode(),
            "embedded_body_sha256": sha256(body),
            "embedded_start_byte": start,
            "embedded_end_byte_exclusive": end,
            "embedded_first_line": first_line,
            "original_body_first_line": 2,
            "body_exactly_preserved": bytes(assembled[start:end]) == body,
        })
        assembled.extend(f"/- END component {name} -/\n".encode())

    tail = (ROOT / "IntegrationTail.lean").read_bytes()
    if tail.startswith(b"import ") or not tail.endswith(b"\n"):
        raise SystemExit("Unexpected integration-tail format")
    assembled.extend(b"\n/- BEGIN new integration declarations -/\n")
    tail_start = len(assembled)
    tail_line = assembled.count(b"\n") + 1
    assembled.extend(tail)
    tail_end = len(assembled)
    assembled.extend(b"/- END new integration declarations -/\n")
    output = bytes(assembled)
    (ROOT / "NumeratorParity.lean").write_bytes(output)

    manifest = {
        "schema_version": 1,
        "repository_scope": "tharunekam/open-math-agents",
        "status": "CANDIDATE_PENDING_COMPILER",
        "mathlib_revision": "0df444a360eaa60ab8c11dca51a86af692955474",
        "lean_toolchain": "leanprover/lean4:v4.33.1",
        "assembled_source": "NumeratorParity.lean",
        "assembled_sha256": sha256(output),
        "assembled_bytes": len(output),
        "assembled_lines": output.count(b"\n"),
        "transformation": "Remove exactly the leading import Mathlib newline from each component; preserve every subsequent byte; surround with inert boundary comments; append the exact integration tail.",
        "components": records,
        "integration_tail": {
            "path": "IntegrationTail.lean",
            "source_sha256": sha256(tail),
            "source_bytes": len(tail),
            "embedded_start_byte": tail_start,
            "embedded_end_byte_exclusive": tail_end,
            "embedded_first_line": tail_line,
            "body_exactly_preserved": output[tail_start:tail_end] == tail,
        },
        "guards": {
            "path": "NumeratorParity.guard.lean",
            "sha256": sha256((ROOT / "NumeratorParity.guard.lean").read_bytes()),
            "selected_declarations": 2,
        },
        "declarations": {
            "path": "NumeratorParity.declarations.json",
            "sha256": sha256((ROOT / "NumeratorParity.declarations.json").read_bytes()),
        },
        "official_checked": False,
        "catalog_acceptance": False,
    }
    (ROOT / "ASSEMBLY.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(json.dumps({"source_sha256": manifest["assembled_sha256"],
                      "bytes": len(output), "lines": manifest["assembled_lines"]}))


if __name__ == "__main__":
    main()
