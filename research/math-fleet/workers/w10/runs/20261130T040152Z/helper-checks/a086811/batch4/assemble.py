#!/usr/bin/env python3
"""Reproduce the exact-byte standalone generic rational integrality source."""

from hashlib import sha1, sha256
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent
COMPONENTS = [
    {
        "path": "components/NumeratorParity.lean",
        "sha256": "44306482ba58d14bfb3bcf8a6d486d31a05724aa29431513c5ce49a4a5f96099",
        "removed_prefix": "import Mathlib\n",
        "provenance": {
            "repository": "tharunekam/open-math-agents",
            "commit": "76832232e27253ea54cd995d2ff755c3cce954f0",
            "path": "research/math-fleet/workers/w10/runs/20261130T040152Z/helper-checks/a086811/batch3/NumeratorParity.lean",
            "git_blob": "db94eb82fecd4efbc9f8f89ce383ff6318775cff",
            "component": "frozen generic numerator parity assembly",
            "hosted_run": "46353869883",
            "verified_declarations": 2,
            "verified_guards": 2,
        },
    },
    {
        "path": "components/WeightedNormalization.lean",
        "sha256": "62a40cba9f5d79e0a378d2a3d2d0832dbdd0054a9ded977d9f8a7947f2035344",
        "removed_prefix": "import ParityPairing\n",
        "provenance": {
            "repository": "tharunekam/open-math-agents",
            "commit": "2583a5cb595a4aa72bcc63b60e528b33b7771fe8",
            "path": "research/math-fleet/workers/w07/verification/WeightedNormalization.lean",
            "git_blob": "1b027e6c4c3b5e5211b68415592bf1b8413f1df2",
            "reuse": "all bytes after the single local import line",
        },
    },
]


def digest(data: bytes) -> str:
    return sha256(data).hexdigest()


def git_blob(data: bytes) -> str:
    return sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def main() -> None:
    source = bytearray(
        b"import Mathlib\n\n"
        b"/- Standalone generic rational integrality assembly.\n"
        b"   Existing component bodies are preserved byte for byte after removing\n"
        b"   only their first import line. See ASSEMBLY.json for exact provenance. -/\n"
    )
    records = []
    for entry in COMPONENTS:
        original = (ROOT / entry["path"]).read_bytes()
        assert digest(original) == entry["sha256"], entry["path"]
        if "git_blob" in entry["provenance"]:
            assert git_blob(original) == entry["provenance"]["git_blob"]
        prefix = entry["removed_prefix"].encode()
        assert original.startswith(prefix), entry["path"]
        body = original[len(prefix):]
        source.extend(f"\n/- BEGIN EXACT BODY: {entry['path']} -/\n".encode())
        begin = len(source)
        first_line = source.count(b"\n") + 1
        source.extend(body)
        end = len(source)
        assert source[begin:end] == body
        records.append({
            **entry,
            "original_bytes": len(original),
            "original_git_blob": git_blob(original),
            "removed_prefix_bytes": len(prefix),
            "body_sha256": digest(body),
            "body_bytes": len(body),
            "assembled_byte_start": begin,
            "assembled_byte_end_exclusive": end,
            "assembled_first_line": first_line,
        })
        source.extend(f"\n/- END EXACT BODY: {entry['path']} -/\n".encode())

    tail = (ROOT / "RationalIntegrationTail.lean").read_bytes()
    source.extend(b"\n/- BEGIN NEW RATIONAL INTEGRATION TAIL -/\n")
    tail_begin = len(source)
    tail_first_line = source.count(b"\n") + 1
    source.extend(tail)
    tail_end = len(source)
    source.extend(b"\n/- END NEW RATIONAL INTEGRATION TAIL -/\n")

    result = bytes(source)
    assert result.count(b"import Mathlib\n") == 1
    assert b"import ParityPairing" not in result
    target = ROOT / "RationalIntegrality.lean"
    target.write_bytes(result)
    manifest = {
        "format_version": 1,
        "status": "candidate_pending_hosted_compilation",
        "repository_scope": "tharunekam/open-math-agents",
        "lean_toolchain": "leanprover/lean4:v4.33.1",
        "mathlib_commit": "0df444a360eaa60ab8c11dca51a86af692955474",
        "assembly_rule": "exact component bodies, removing only the recorded initial import lines; inert boundary comments and exact new integration tail",
        "components": records,
        "tail": {
            "path": "RationalIntegrationTail.lean",
            "sha256": digest(tail),
            "bytes": len(tail),
            "assembled_byte_start": tail_begin,
            "assembled_byte_end_exclusive": tail_end,
            "assembled_first_line": tail_first_line,
        },
        "source": {
            "path": target.name,
            "sha256": digest(result),
            "bytes": len(result),
            "lines": result.count(b"\n"),
        },
        "guards": {
            "path": "RationalIntegrality.guard.lean",
            "sha256": digest((ROOT / "RationalIntegrality.guard.lean").read_bytes()),
        },
        "declarations": {
            "path": "RationalIntegrality.declarations.json",
            "sha256": digest((ROOT / "RationalIntegrality.declarations.json").read_bytes()),
            "count": 3,
        },
    }
    (ROOT / "ASSEMBLY.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(json.dumps({"source": manifest["source"], "guards": manifest["guards"],
                      "declarations": manifest["declarations"]}, indent=2))


if __name__ == "__main__":
    main()
