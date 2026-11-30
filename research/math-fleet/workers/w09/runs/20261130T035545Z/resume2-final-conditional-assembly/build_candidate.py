#!/usr/bin/env python3
"""Reproduce the bounded final conditional source; no compiler/network execution.

Without --write, check the frozen candidate.  With --write, write only this
directory's FinalConditionalH2.lean and CAP_AUDIT.json.
"""
from pathlib import Path
import argparse
import hashlib
import importlib.util
import json
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
ADAPTER = ROOT / "resume2-helper-request-review/adapter.snapshot.py"
ADAPTER_SHA = "e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf"
BASES = [
    ("structural_transfer", "resume2-structural-transfer/StructuralTransfer.lean",
     "5bfb79c5b4e737aa7c2f8a3522fc99903a89280eddcd606eab451ccb1b184955"),
    ("affine_order_arithmetic", "resume2-container-order/AffineOrderArithmetic.lean",
     "b24b96ed83a9bf709cd8c8930a3506093910401f2b3c61d1912a912a4b1e38b1"),
    ("actual_order_extension", "resume2-container-order/ContainerOrder.inc",
     "8f93696e317d898b3e548f9ddae90c0e7c867de71b9d316f13ffc6745340544f"),
    ("new_final_corollary", "resume2-final-conditional-assembly/FinalConditionalExtension.inc",
     "e3e4ec41a43e906f0d625099a2448fb3c69acd3036f487a21e7111a15a6ac8e5"),
]
REPAIRS = [
    ("linear_and_generator",
     "resume2-linear-cardinality/LinearAutomorphismSubgroupBound.lean",
     "020c981aaca41ce522290a8fbed4e7545e48da0ca4aea1b58e350ad58e9634d9",
     "resume2-ci-repair-linear/LinearAutomorphismSubgroupBound.lean",
     "52714416471ba4c96f7b48b7da6ef6202e57545fdd2a374ad13feebd8f7735da"),
    ("factorization_chain",
     "resume2-counting/FactorizationChainCount.lean",
     "a4277d148c8384f2e61b97e1c3dafc0ff329ca730666f3ecbe756e9322f5830f",
     "resume2-ci-repair-chain/FactorizationChainCount.lean",
     "919c815cffb460cf738aeeb50ff7b5aaf63960d52cc5d9503cbc1c984d1bc300"),
    ("kernel_lift_counting",
     "resume2-counting/KernelLiftCounting.lean",
     "9e98d91b0311de3e3573fc33d8e0f74109069c2f9321257e79bfa64e14148974",
     "resume2-ci-repair-kernel/KernelLiftCounting.lean",
     "970e64b20a3b86c67eb310a60d90d597dfa2758ebd998eb5ded446ba90902133"),
]


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def load(path, expected):
    raw = (ROOT / path).read_bytes()
    assert sha(raw) == expected, path
    return raw.decode("utf-8")


def record(path, text):
    raw = text.encode("utf-8")
    return {"path": path, "sha256": sha(raw), "bytes": len(raw),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def body(text):
    return re.sub(r"\Aimport Mathlib\s*\n", "", text, count=1).strip()


def remove_standalone_module_comments(text):
    """Remove only /-! ... -/ documentation, preserving every newline.

    Quoted strings, escapes, line comments, and nested block comments are
    respected. Each removed module comment must occupy complete source lines.
    All ordinary comments and declaration documentation are retained.
    """
    ranges, i, quoted = [], 0, False
    while i < len(text):
        if quoted:
            if text[i] == "\\":
                i += 2
                continue
            if text[i] == '"':
                quoted = False
            i += 1
            continue
        if text[i] == '"':
            quoted = True
            i += 1
            continue
        if text[i:i + 2] == "--":
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
            continue
        if text[i:i + 2] == "/-":
            start, end, depth = i, i + 2, 1
            while depth:
                assert end < len(text), "unterminated block comment"
                if text[end:end + 2] == "/-":
                    depth += 1
                    end += 2
                elif text[end:end + 2] == "-/":
                    depth -= 1
                    end += 2
                else:
                    end += 1
            if text[start:start + 3] == "/-!":
                before = text[text.rfind("\n", 0, start) + 1:start]
                next_lf = text.find("\n", end)
                after = text[end:len(text) if next_lf < 0 else next_lf]
                assert not before.strip() and not after.strip(), "inline module comment"
                ranges.append((start, end))
            i = end
            continue
        i += 1
    assert not quoted, "unterminated string"
    result = text
    for start, end in reversed(ranges):
        result = result[:start] + "\n" * text[start:end].count("\n") + result[end:]
    return result, ranges


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    assert sha(ADAPTER.read_bytes()) == ADAPTER_SHA
    spec = importlib.util.spec_from_file_location("final_assembly_adapter", ADAPTER)
    adapter = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(adapter)
    inputs = [(role, path, load(path, digest)) for role, path, digest in BASES]
    unpatched = "import Mathlib\n\n" + "\n\n".join(body(t) for _, _, t in inputs) + "\n"
    complete = unpatched
    repair_records = []
    reversible = []
    for role, old_path, old_sha, new_path, new_sha in REPAIRS:
        old, new = load(old_path, old_sha), load(new_path, new_sha)
        old_body, new_body = body(old), body(new)
        assert complete.count(old_body) == 1, old_path
        complete = complete.replace(old_body, new_body, 1)
        reversible.append((old_body, new_body))
        repair_records.append({"role": role, "old": record(old_path, old),
                               "new": record(new_path, new), "whole_body_replacements": 1})
    restored = complete
    for old_body, new_body in reversed(reversible):
        restored = restored.replace(new_body, old_body, 1)
    assert restored == unpatched
    assert "Subgroup.closure_le.mpr" not in complete
    assert complete.count("(Subgroup.closure_le _).mpr") == 7
    gen = load("resume2-ci-repair-linear/FiniteGroupGeneratorBound.lean",
               "13e71b206a61a0b0d03f27dccdfd3c49a6d23d474a94db0993bf716f1f2442a9")
    assert complete.count(body(gen)) == 1
    header = lambda text: [(p or "", n, " ".join(h.split())) for p, n, h in re.findall(
        r"^(private )?theorem\s+(\w+)\s+(.*?)\s*:=",
        adapter.stripped_comments(text), re.M | re.S)]
    assert header(unpatched) == header(complete)
    compact, ranges = remove_standalone_module_comments(complete)
    normalized = lambda text: "\n".join(line.rstrip() for line in
                                          adapter.stripped_comments(text).splitlines())
    assert normalized(complete) == normalized(compact)
    assert header(complete) == header(compact)
    adapter.check_source_policy(compact.encode(), "source")
    assert len(compact.encode()) <= adapter.MAX_SOURCE_BYTES
    assert len(re.findall(r"^import Mathlib$", compact, re.M)) == 1
    assert sha(compact.encode()) == "e436403923a6b8187ba426c9fe527d5de2efe3ce15dfdaafe02e12f712fd2fdc"
    audit = {
        "status": "complete bounded source assembly; no compiler run or target acceptance",
        "base_inputs": [{"role": role, **record(path, text)} for role, path, text in inputs],
        "exact_dependency_repairs": repair_records,
        "all_replacements_reversible": True,
        "all_existing_theorem_headers_preserved": True,
        "public_theorems_including_new_corollary": sum(not p for p, _, _ in header(compact)),
        "private_theorems": sum(bool(p) for p, _, _ in header(compact)),
        "new_public_corollaries": 1,
        "nested_repaired_generator_occurrences": 1,
        "known_unqualified_closure_le_mpr_sites_remaining": 0,
        "additional_proof_edits_beyond_exact_repair_blocks": 0,
        "untrimmed_sha256": sha(complete.encode()),
        "untrimmed_bytes": len(complete.encode()),
        "over_source_cap_before_trimming": len(complete.encode()) - adapter.MAX_SOURCE_BYTES,
        "removed_module_comments": [{"original_start_line": complete[:a].count("\n") + 1,
                                     "original_end_line": complete[:b].count("\n") + 1,
                                     "bytes": len(complete[a:b].encode()),
                                     "sha256": sha(complete[a:b].encode())} for a, b in ranges],
        "module_comments_removed": len(ranges),
        "module_comment_bytes": sum(len(complete[a:b].encode()) for a, b in ranges),
        "newline_bytes_retained": sum(complete[a:b].count("\n") for a, b in ranges),
        "comment_stripped_code_equal_with_exact_newlines_and_indentation": True,
        "candidate": record("resume2-final-conditional-assembly/FinalConditionalH2.lean", compact),
        "source_cap": adapter.MAX_SOURCE_BYTES,
        "headroom_bytes": adapter.MAX_SOURCE_BYTES - len(compact.encode()),
        "single_Mathlib_import": True,
        "source_policy": "pass unchanged adapter",
        "remaining_mathematical_premise": "Existence of C satisfying FinLargeOrbitTupleBound C.",
        "no_dependencies_omitted": True,
        "no_new_compilation": True,
        "no_immutable_request_binding": True,
        "no_remote_action": True,
    }
    target = HERE / "FinalConditionalH2.lean"
    if args.write:
        target.write_text(compact)
        (HERE / "CAP_AUDIT.json").write_text(json.dumps(audit, indent=2) + "\n")
    else:
        assert target.read_bytes() == compact.encode()
        if (HERE / "CAP_AUDIT.json").exists():
            assert json.loads((HERE / "CAP_AUDIT.json").read_text()) == audit
    print(json.dumps({"source_sha256": sha(compact.encode()), "source_bytes": len(compact.encode()),
                      "headroom_bytes": audit["headroom_bytes"],
                      "public_theorems": audit["public_theorems_including_new_corollary"],
                      "private_theorems": audit["private_theorems"]}))


if __name__ == "__main__":
    main()
