"""Build a deterministic Green14 H1 source ZIP from an authenticated Actions result."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import tempfile
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
MOD = ROOT / "finite/modular"
HEAD = "8afe98ba8bb11677423b6ebf3de8a5b2ab9ded1f"
RUN = "46362408453"
MAIN = "95ac2f58f70a52fc53d75413489bc6a47bf3464b6b3cb2c03467b2d251af1b61"
MANIFEST = "2ae0a6a2f1c3faff9373d653b8ef078cb6508d5aedd63913979adcfc2e462f80"
TARGET = "OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1.H1"
AUDITOR = "188f01ef6bb19ba659912509235b7eab0a3ccc06b0395a94acc628c520f8b4e4"
STAMP = (1980, 1, 1, 0, 0, 0)
INPUTS = {
    "tools/generate.py": ("finite/modular/generate.py", "57506d755c5326b284cfdefc5b98df76d4eab142f58de0f4b6764fd7552586d2"),
    "tools/run_kernel_batch.py": ("finite/modular/run_kernel_batch.py", AUDITOR),
    "tools/foundation.py": ("finite/modular/foundation.py", "d283f2ef2c400204628d401e06ad5a5efa5c20a9e05374610c077ce2c5b00c9a"),
    "tools/solve.cpp": ("finite/solve.cpp", "eb2529e6cbcb54a5f02751de6702e7c316958e6f0aec6c0b72cdd8a473a22676"),
    "tools/replay_green14.cpp": ("verification/replay_green14.cpp", "6318555c35e54de1d255100f5676e06eb28a3a6aa52f9dc84ed9b441b6ea6038"),
    "inputs/repaired-ninebit.lean": ("finite/segmented-v2-abstract/Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.lean",
                                    "b3e60a2b09b537e2814a3126c3f7bae5969143bff82ba812d213b88c25c4246b"),
    "inputs/Green15DirectCut82Standalone.lean": ("finite/diagnostics/direct-cut82/Green15DirectCut82Standalone.lean",
                                                  "ee3d3f59cd285c906ba74ff31bfb31ffc6be79f42cc06885944c02dc8a1bf30c"),
}


def require(value, message):
    if not value:
        raise ValueError(message)


def file_hash(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def auditor():
    path = MOD / "run_kernel_batch.py"
    require(not path.is_symlink() and file_hash(path) == AUDITOR, "incorrect assembly auditor")
    spec = importlib.util.spec_from_file_location("green14_receipt_auditor", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def evidence_files(r, artifact, manifest):
    r.directory(artifact)
    result = r.read_json(artifact / "result.json")
    provenance = {"run_head": HEAD, "run_id": RUN, "manifest_sha256": MANIFEST,
                  "pilot_run": r.PILOT_RUN, "pilot_head": r.PILOT_HEAD, "namespace": r.NS,
                  "target": TARGET, "runner_sha256": AUDITOR}
    require(result["provenance"] == provenance and result["schema"] == "green14-modular-assembly-v1",
            "assembly provenance does not match the frozen run")
    require(result["kernel_verified_H1"] is True and result["official_acceptance"] is False
            and result["declaration"] == "OMA.solution" and result["target"] == TARGET,
            "successful exact-target assembly required")
    require(result["verified_cut_ids"] == manifest["all_cut_ids"] and len(result["verified_cut_ids"]) == 215
            and all(type(i) is int for i in result["verified_cut_ids"]), "incorrect cut coverage")
    require(result["main_source"] == manifest["files"]["Main"] and result["main_source"]["sha256"] == MAIN,
            "incorrect Main source")
    hashes = result["receipt_sha256"]
    require(len(hashes) == len(set(hashes)) == 16 and all(re.fullmatch("[0-9a-f]{64}", h) for h in hashes),
            "expected 16 distinct authenticated batch receipts")
    guard = r.regular(artifact / "Green15VerifiedGuard.lean")
    require(guard.read_bytes() == r.IMPORT_GUARD and result["guard_source"] == r.fingerprint(guard),
            "incorrect independent imported guard")
    files = {"evidence/result.json": artifact / "result.json", "evidence/Green15VerifiedGuard.lean": guard}
    for key, name, guarded in [("main_check", "Main.log", False), ("import_guard", "ImportGuard.log", True)]:
        stage = result[key]
        path = artifact / "logs" / name
        require(type(stage["exit_code"]) is int and stage["exit_code"] == 0
                and stage["timeout_seconds"] == 1800 and 0 <= stage["elapsed_seconds"] < float("inf"),
                f"invalid compiler status for {key}")
        require(stage["log"] == r.fingerprint(path), f"incorrect compiler log for {key}")
        require(stage["axioms"] == r.audit_log(path, "OMA.solution", guarded) == sorted(r.ALLOWED),
                f"incorrect axiom report for {key}")
        cmd = stage["command"]
        if guarded:
            require(cmd[:-1] == r.FLAGS and re.fullmatch(r"green14-import-[a-zA-Z0-9_-]+/Green15VerifiedGuard\.lean",
                                                         cmd[-1]), "wrong import-check command")
            require(re.search(r"(?m)^OMA\.solution\s*:\s*" + re.escape(TARGET) + r"\s*$",
                              path.read_text()), "log does not print the exact target")
        else:
            require(cmd == r.command_for("Main"), "wrong Main compile command")
        files["evidence/logs/" + name] = path
    return files


README = """# Green14 H1 source and kernel evidence

Color 0 through 216 red or blue. Suppose 108 and 112 are red, 109 through 111 are blue, and the interval contains neither a red three-term arithmetic progression nor a blue fifteen-term arithmetic progression with positive difference. Then some integer d between 1 and 108 makes both 217 − 2d and 217 − d red.

Lean verified `OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1.H1`. Main imports 215 unconditional cut proofs. A separate module imported Main and checked the exact registered type. The axiom reports list `propext`, `Classical.choice` and `Quot.sound`. The included Pilot is a diagnostic conditional on 214 cuts. Main does not import it. [Assembly run](https://github.com/tharunekam/open-math-agents/actions/runs/46362408453)

The registered H1 is one leaf of the reduction. The catalog's unchanged submission gate requires a single size-limited file and restricts imports. This modular source therefore has no official catalog acceptance.

## Inspect the proof

- `Green15H1/` and `manifest.json` contain all 218 frozen Lean files and their hashes.
- `evidence/` contains the unmodified assembly receipt, independent guard, and raw compiler logs. The receipt records the 16 batch-receipt hashes and all 215 terminal IDs.
- `PROOF.md` explains the endpoint transfer and the checked finite search.
- `REPRODUCE-REPOSITORY.md` gives the dependency setup and the commands to compile Common, the cuts, Main, and the independent guard.

The catalog import snapshot is `1802130f1dd8e2b387fb77e9475d80218d2ddf04`. The runtime uses Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, formal-conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The assembly ran at `8afe98ba8bb11677423b6ebf3de8a5b2ab9ded1f`.

## Regenerate the source from this archive

From the extracted archive root, use Python 3.11 or later and a C++20 compiler. Run on a little-endian system for the native trace. Choose a fresh output directory.

```sh
set -eu
mkdir rebuilt
g++ -O3 -std=c++20 -march=native tools/solve.cpp -o rebuilt/solve
rebuilt/solve rebuilt/trace112.u16 112
g++ -O3 -std=c++20 -march=native tools/replay_green14.cpp -o rebuilt/replay
rebuilt/replay H1 rebuilt/trace112.u16
python3 tools/generate.py inputs/repaired-ninebit.lean rebuilt/trace112.u16 \\
  inputs/Green15DirectCut82Standalone.lean rebuilt/generated
cmp manifest.json rebuilt/generated/manifest.json
diff -qr Green15H1 rebuilt/generated/Green15H1
```

The ordinary trace has 10,875,411 records and SHA-256 `57ba22b6d775d76e5573af80a37f7a1a8a510e9afa7baac5b1dc6234e82ccb16`. The generator checks all three inputs. Running `sha256sum -c SHA256SUMS` checks every archived payload file.
"""


def inventory(r, artifact):
    manifest = r.validate_sources(MOD / "full")
    require(r.MANIFEST_SHA == MANIFEST and manifest["files"]["Main"]["sha256"] == MAIN,
            "unexpected local source inventory")
    files = evidence_files(r, artifact, manifest)
    files["manifest.json"] = MOD / "full/manifest.json"
    for stem in manifest["files"]:
        name = f"Green15H1/{stem}.lean"
        files[name] = MOD / "full" / name
    for name, (relative, sha) in INPUTS.items():
        path = r.regular(ROOT / relative)
        require(file_hash(path) == sha, f"incorrect frozen reproduction input {relative}")
        files[name] = path
    files["README.md"] = README.encode()
    files["REPRODUCE-REPOSITORY.md"] = MOD / "REPRODUCE-REPOSITORY.md"
    proof = r.regular(MOD / "PROOF.md").read_text()
    require("## Exact statement" in proof and TARGET in proof, "missing proof overview")
    if "are pending in run" in proof:
        start = proof.index("**Verification status.**")
        end = proof.index("\n\n", start)
        proof = proof[:start] + ("**Verification status.** The assembly verified all 215 cuts and compiled "
                                  "the exact registered H1. A fresh import checked its type and axioms. "
                                  "[Kernel run](https://github.com/tharunekam/open-math-agents/actions/runs/46362408453)") + proof[end:]
    proof = proof.replace("is being verified through a research workflow", "was verified through a research workflow")
    proof = proof.replace("](REPRODUCE.md)", "](README.md)")
    proof = proof.replace("](../../verification/green14_catalog_packaging_review.json)", "](packaging-review.json)")
    files["PROOF.md"] = proof.encode()
    files["packaging-review.json"] = ROOT / "verification/green14_catalog_packaging_review.json"
    return files, manifest


def payload(value):
    return value if isinstance(value, bytes) else value.read_bytes()


def build(artifact, output):
    r = auditor()
    files, manifest = inventory(r, artifact)
    digests = {}
    for name, src in files.items():
        digests[name] = hashlib.sha256(src).hexdigest() if isinstance(src, bytes) else r.fingerprint(src)["sha256"]
    for stem, expected in manifest["files"].items():
        require(digests[f"Green15H1/{stem}.lean"] == expected["sha256"], f"changed module {stem}")
    sums = "".join(f"{digests[name]}  {name}\n" for name in sorted(digests)).encode()
    files["SHA256SUMS"] = sums
    digests["SHA256SUMS"] = hashlib.sha256(sums).hexdigest()
    require(output.parent.is_dir() and not output.exists() and not output.is_symlink(), "choose a fresh output ZIP")
    with tempfile.TemporaryDirectory(dir=output.parent, prefix="green14-bundle-") as tmp:
        tentative = Path(tmp) / "bundle.zip"
        with ZipFile(tentative, "x") as archive:
            for name in sorted(files):
                info = ZipInfo(name, STAMP)
                info.create_system = 3
                info.external_attr = 0o100644 << 16
                archive.writestr(info, payload(files[name]), compress_type=ZIP_DEFLATED, compresslevel=9)
        with ZipFile(tentative) as check:
            require(check.namelist() == sorted(files), "incorrect ZIP member order or names")
            for entry in check.infolist():
                with check.open(entry) as stream:
                    require(entry.date_time == STAMP and hashlib.file_digest(stream, "sha256").hexdigest()
                            == digests[entry.filename], f"archive readback failed: {entry.filename}")
        os.link(tentative, output)
    print(json.dumps({"zip": str(output), "sha256": file_hash(output), "bytes": output.stat().st_size,
                      "members": len(files), "lean_sources": len(manifest["files"]), "verified_cut_ids": 215}))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("final_artifact", type=Path, help="directory containing the authentic assembly result.json")
    parser.add_argument("output_zip", type=Path, help="new output ZIP path")
    args = parser.parse_args()
    build(args.final_artifact, args.output_zip)
