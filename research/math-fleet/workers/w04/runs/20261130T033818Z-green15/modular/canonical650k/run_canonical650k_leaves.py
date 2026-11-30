"""Authenticate, compile in isolated processes and collect 56 proposed Green14 terminal proofs."""
import argparse
from contextlib import contextmanager
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time

ARCHIVE = "b1e7eed652f004466925eb5ffc04b302e34becef3a9e5a8780c99979005d9f62"
GRAPH = "5700f7ddafba74a0895f471af995737e117394046964de5cf41eae1591421ea0"
LEAVES = "69355af01c485109e3c77f9248648225d1c1793878b914e06625d48e3ff9ec11"
CORE = "188f01ef6bb19ba659912509235b7eab0a3ccc06b0395a94acc628c520f8b4e4"
LINT = "6dcf3edf50353063d982d6f9b54bdfa86bb8ef4772e8df2d0a86ec09302348ee"
PARENT = "Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1"
ROOT_IMPORT = "OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1"
OBJ = Path(".lake/build/lib/lean")
N = 16


def need(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    need(path.is_file() and not path.is_symlink(), f"expected regular file {path}")
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def core(path):
    need(sha(path) == CORE, "incorrect pinned auditor")
    spec = importlib.util.spec_from_file_location("green14_pinned_auditor", path)
    r = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(r)
    return r


def unpack(archive, out):
    need(sha(archive) == ARCHIVE, "incorrect canonical source archive")
    out.mkdir(parents=True, exist_ok=False)
    seen = set()
    with tarfile.open(archive, "r:gz") as tar:
        for item in tar:
            name = item.name
            need(item.isfile() and 0 < item.size <= 512 * 1024 and name not in seen and
                 (name in {"manifest.json", "proof-manifest.json"} or re.fullmatch(
                     r"(?:reductions|proofs|guards|proof-guards)/Green14\.W_3_15(?:\.[RH]\d+)+\.lean(?:\.txt)?", name)),
                 f"unsafe/noncanonical archive member {name}")
            seen.add(name)
            path = out / name
            path.parent.mkdir(exist_ok=True)
            with tar.extractfile(item) as src, path.open("xb") as dst:
                shutil.copyfileobj(src, dst)
    need(len(seen) == 152 and sha(out / "manifest.json") == GRAPH and
         sha(out / "proof-manifest.json") == LEAVES, "incorrect archive inventory")


def inventory(r, src):
    need(sha(src / "manifest.json") == GRAPH and sha(src / "proof-manifest.json") == LEAVES,
         "incorrect case/leaf manifests")
    graph, proofs = r.read_json(src / "manifest.json"), r.read_json(src / "proof-manifest.json")
    reds, leaves = graph["reductions"], proofs["proofs"]
    need(graph["registered_parent"] == PARENT and len(reds) == 19 and
         proofs["case_graph_manifest_sha256"] == GRAPH and len(leaves) == 56, "incorrect frontier")
    available = {ROOT_IMPORT}
    for row in reds:
        rid = row["reduction"]
        module = "OMAReductions.R_" + rid.replace(".", "_")
        need(row["result_module"] == module and module not in available and row["import_module"] in available,
             "incorrect reduction identity or order")
        available.add(module)
        name = rid + ".lean"
        need(r.fingerprint(src / "reductions" / name) == {"sha256": row["source_sha256"], "bytes": row["source_bytes"]}
             and sha(src / "guards" / (name + ".txt")) == row["guard_sha256"], "incorrect reduction source or guard")
    ref = {row["heap"]: row for row in graph["terminals"]}
    by_heap = {row["heap"]: row for row in leaves}
    need(len(by_heap) == 56 and by_heap.keys() == ref.keys(), "incorrect terminal IDs")
    for row in leaves:
        item = ref[row["heap"]]
        need(all(row[k] == item[k] for k in ["path", "target", "parent_import", "conditional_statement_sha256",
                                             "native_actions"]) and row["parent_import"] in available,
             "terminal does not match its parent")
        source, guard = src / row["path"], src / row["guard_path"]
        need(r.fingerprint(source) == {"sha256": row["source_sha256"], "bytes": row["source_bytes"]} and
             row["source_bytes"] <= 512 * 1024 and sha(guard) == row["guard_sha256"], "incorrect proof/guard bytes")
        text = guard.read_text()
        need(text.startswith(f"#check (_root_.OMA.solution : _root_.{row['target']})\n#check (_root_.OMA.solution :\n")
             and text.endswith("#print axioms _root_.OMA.solution\n"), "missing named or literal guard")
    for folder, expected in [
        ("reductions", [r["reduction"] + ".lean" for r in reds]),
        ("guards", [r["reduction"] + ".lean.txt" for r in reds]),
        ("proofs", [Path(r["path"]).name for r in leaves]),
        ("proof-guards", [Path(r["guard_path"]).name for r in leaves])]:
        r.strict_names(src / folder, expected)
    return reds, by_heap


def partition(leaves):
    batches = [[] for _ in range(N)]
    loads = [0] * N
    for row in sorted(leaves.values(), key=lambda e: (-e["native_actions"], e["heap"])):
        idx = min(range(N), key=lambda i: (loads[i], i))
        batches[idx].append(row["heap"])
        loads[idx] += row["native_actions"]
    return batches


def origin(r):
    run, head = os.environ["GITHUB_RUN_ID"], os.environ["GITHUB_SHA"]
    need(re.fullmatch(r"\d+", run) and re.fullmatch(r"[0-9a-f]{40}", head), "invalid run identity")
    return {"run_id": run, "run_head": head, "manifest_sha256": GRAPH, "proof_manifest_sha256": LEAVES,
            "runner_sha256": sha(Path(__file__).resolve()), "auditor_sha256": CORE,
            "source_archive_sha256": ARCHIVE, "formal_conjectures": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
            "mathlib": "0df444a360eaa60ab8c11dca51a86af692955474", "lean_version": "4.33.1"}


@contextmanager
def fresh_file(path, data):
    with path.open("xb") as stream:
        try:
            stream.write(data)
        except BaseException:
            path.unlink(missing_ok=True)
            raise
    try:
        yield
    finally:
        path.unlink()


def stock_lint(r, catalog, src, reds, leaves, dest):
    need(sha(catalog / "tools/lint.py") == LINT, "incorrect stock linter")
    dest.mkdir()
    with tempfile.TemporaryDirectory() as tmp:
        fixture = Path(tmp)
        for folder in ["tools", "data", "statements"]:
            (fixture / folder).symlink_to((catalog / folder).resolve(), target_is_directory=True)
        (fixture / "proofs").mkdir()
        (fixture / "reductions").mkdir()
        for p in (catalog / "reductions").glob("*.lean"):
            (fixture / "reductions" / p.name).symlink_to(p.resolve())
        jobs = [("reductions/" + v["reduction"] + ".lean", v["parent_proposition"],
                 v["result_module"].replace("OMAReductions.", "OMA.") + ".main", v["import_module"])
                for v in reds]
        jobs += [(v["path"], v["target"], "OMA.solution", v["parent_import"]) for v in leaves.values()]
        reports = {}
        for name, target, decl, parent in jobs:
            (fixture / name).symlink_to((src / name).resolve())
            cmd = [sys.executable, "-I", "tools/lint.py", name, "data/catalog.json"]
            result = subprocess.run(cmd, cwd=fixture, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=90)
            log = dest / (Path(name).name + ".json")
            log.write_bytes(result.stdout)
            need(result.returncode == 0, f"stock lint failed for {name}: {result.stdout!r}")
            report = r.read_json(log)
            need(report["ok"] is True and report["file"] == name and report["target"] == target and
                 report["theorem"] == decl and report["imports"] == parent, f"wrong stock lint target for {name}")
            reports[name] = r.fingerprint(log)
        return reports


def execute(r, project, dest, key, argv, decl, timeout):
    log, metrics = dest / (key + ".log"), dest / (key + ".time")
    command = ["/usr/bin/time", "-v", "-o", str(metrics), *argv]
    r.TIMEOUT = timeout
    started = time.monotonic()
    try:
        stage = r.execute(project, log, command, decl, True)
    except Exception as exc:
        r.write_json(dest / (key + "-failure.json"), {"error": str(exc), "timeout_seconds": timeout,
                     "command": command, "elapsed_seconds": round(time.monotonic() - started, 3)})
        raise
    finally:
        for path in [log, metrics]:
            if path.is_file():
                print(path.read_text(errors="replace"), flush=True)
    stage["resources"] = r.fingerprint(metrics)
    return stage


def audit_stage(r, dest, key, stage, argv, decl, timeout, target=None):
    cmd = stage["command"]
    log, metrics = dest / (key + ".log"), dest / (key + ".time")
    need(cmd[:3] == ["/usr/bin/time", "-v", "-o"] and Path(cmd[3]).name == metrics.name and cmd[4:] == argv
         and type(stage["exit_code"]) is int and stage["exit_code"] == 0 and stage["timeout_seconds"] == timeout
         and 0 <= stage["elapsed_seconds"] < float("inf") and r.fingerprint(log) == stage["log"]
         and r.fingerprint(metrics) == stage["resources"] and r.audit_log(log, decl, True) == stage["axioms"],
         f"invalid stage evidence for {decl}/{key}")
    metrics_text = metrics.read_text()
    need(re.search(r"(?m)^\s*Exit status: 0\s*$", metrics_text) and
         re.search(r"Maximum resident set size \(kbytes\): [1-9]\d*", metrics_text), "invalid resource report")
    if target is not None:
        text = log.read_text()
        need(len(re.findall(r"(?m)^OMA\.solution\s*:", text)) == 2 and
             re.search(r"(?m)^OMA\.solution\s*:\s*" + re.escape(target) + r"\s*$", text),
             "both the literal-board and named type checks must print")


def source_argv(r, subpath):
    p = Path(subpath)
    return r.FLAGS + ["-o", (OBJ / p.with_suffix(".olean")).as_posix(), p.as_posix()]


def foundation(r, args, reds, leaves, provenance):
    out, project, src = args.output, args.project, args.inputs
    (out / "objects").mkdir()
    (out / "logs").mkdir()
    lint = stock_lint(r, args.catalog, src, reds, leaves, out / "lint")
    stems = [v["result_module"].split(".")[1] for v in reds]
    objdir = r.directory(project / OBJ / "OMAReductions")
    entries = []
    with r.isolate_objects(objdir, stems):
        for row, stem in zip(reds, stems, strict=True):
            name = row["reduction"] + ".lean"
            raw = (src / "reductions" / name).read_bytes()
            checked = raw + b"\n" + (src / "guards" / (name + ".txt")).read_bytes()
            path = "OMAReductions/" + stem + ".lean"
            decl = "OMA." + stem + ".main"
            with fresh_file(project / path, checked):
                stage = execute(r, project, out / "logs", stem, source_argv(r, path), decl, 300)
            objects = r.required_objects(objdir, stem)
            r.copy_objects(objdir, out / "objects", objects)
            entries.append({"module": row["result_module"], "source_sha256": row["source_sha256"],
                            "guard_sha256": row["guard_sha256"], "augmented": r.byte_fingerprint(checked),
                            "stage": stage, "objects": objects})
    r.write_json(out / "foundation.json", {"schema": "canonical650k-foundation-v1", "provenance": provenance,
                 "lint_sha256": LINT, "lint": lint, "reductions": entries, "batches": partition(leaves)})


def check_foundation(r, root, src, reds, leaves, provenance):
    r.strict_names(root, ["foundation.json", "objects", "logs", "lint"])
    info = r.read_json(root / "foundation.json")
    need(info["schema"] == "canonical650k-foundation-v1" and info["provenance"] == provenance and
         info["lint_sha256"] == LINT and info["batches"] == partition(leaves) and
         len(info["reductions"]) == 19, "incorrect foundation provenance or batch partition")
    sources = {"reductions/" + x["reduction"] + ".lean": (x["parent_proposition"],
               x["result_module"].replace("OMAReductions.", "OMA.") + ".main", x["import_module"]) for x in reds}
    sources.update({x["path"]: (x["target"], "OMA.solution", x["parent_import"]) for x in leaves.values()})
    need(set(sources) == set(info["lint"]), "incomplete stock lint inventory")
    r.strict_names(root / "lint", [Path(k).name + ".json" for k in sources])
    for name, (target, decl, parent) in sources.items():
        p = root / "lint" / (Path(name).name + ".json")
        report = r.read_json(p)
        need(r.fingerprint(p) == info["lint"][name] and report["file"] == name and report["ok"] is True and
             (report["target"], report["theorem"], report["imports"]) == (target, decl, parent), "invalid stock lint evidence")
    objects, logs = {}, []
    for row, entry in zip(reds, info["reductions"], strict=True):
        stem = row["result_module"].split(".")[1]
        checked = (src / "reductions" / (row["reduction"] + ".lean")).read_bytes() + b"\n" + (
            src / "guards" / (row["reduction"] + ".lean.txt")).read_bytes()
        need((entry["module"], entry["source_sha256"], entry["guard_sha256"], entry["augmented"]) ==
             (row["result_module"], row["source_sha256"], row["guard_sha256"], r.byte_fingerprint(checked)),
             "incorrect foundation source")
        audit_stage(r, root / "logs", stem, entry["stage"], source_argv(r, "OMAReductions/" + stem + ".lean"),
                    "OMA." + stem + ".main", 300)
        logs.extend([stem + ".log", stem + ".time"])
        need(r.required_objects(root / "objects", stem) == entry["objects"], "wrong foundation object")
        objects.update(entry["objects"])
    r.strict_names(root / "logs", logs)
    r.strict_names(root / "objects", objects)
    return objects


def leaf_data(r, src, row):
    stem = f"Canonical650kLeaf{row['heap']}"
    guard = (src / row["guard_path"]).read_bytes()
    original = (src / row["path"]).read_bytes()
    checked = original + b"\n" + guard
    imported = f"import {stem}\n\n".encode() + guard
    binding = {"heap": row["heap"], "path": row["path"], "target": row["target"],
               "parent_import": row["parent_import"], "source": r.byte_fingerprint(original),
               "guard": r.byte_fingerprint(guard), "augmented_source": r.byte_fingerprint(checked),
               "import_source": r.byte_fingerprint(imported), "native_actions": row["native_actions"]}
    return stem, checked, imported, binding


def check_leaf(r, project, src, dest, row):
    dest.mkdir()
    (dest / "objects").mkdir()
    stem, checked, imported, entry = leaf_data(r, src, row)
    source_name, guard_name = stem + ".lean", stem + "Guard.lean"
    (dest / guard_name).write_bytes(imported)
    objdir = r.directory(project / OBJ)
    with r.isolate_objects(objdir, [stem]):
        with fresh_file(project / source_name, checked):
            entry["source_check"] = execute(r, project, dest, "source", source_argv(r, source_name), "OMA.solution", 1800)
        entry["objects"] = r.required_objects(objdir, stem)
        r.copy_objects(objdir, dest / "objects", entry["objects"])
        with fresh_file(project / guard_name, imported):
            entry["import_check"] = execute(r, project, dest, "import", r.FLAGS + [guard_name], "OMA.solution", 300)
    audit_leaf(r, src, dest, row, entry)
    return entry


def audit_leaf(r, src, dest, row, entry):
    stem, _, imported, binding = leaf_data(r, src, row)
    need(set(entry) == set(binding) | {"objects", "source_check", "import_check"} and
         all(entry[k] == v for k, v in binding.items()), "incorrect leaf source/guard identity")
    guard_name = stem + "Guard.lean"
    r.strict_names(dest, ["source.log", "source.time", "import.log", "import.time", "objects", guard_name])
    need(r.regular(dest / guard_name).read_bytes() == imported, "fresh imported guard file differs")
    audit_stage(r, dest, "source", entry["source_check"], source_argv(r, stem + ".lean"), "OMA.solution", 1800,
                row["target"])
    audit_stage(r, dest, "import", entry["import_check"], r.FLAGS + [guard_name], "OMA.solution", 300,
                row["target"])
    need(entry["source_check"]["axioms"] == entry["import_check"]["axioms"], "imported axioms changed")
    r.strict_names(dest / "objects", entry["objects"])
    need(r.required_objects(dest / "objects", stem) == entry["objects"], "compiled leaf object mismatch")


def do_batch(r, args, reds, leaves, provenance):
    idx, here, project = args.batch, args.output, args.project
    need(0 <= idx < N, "batch must be 0..15")
    installed = check_foundation(r, args.foundation, args.inputs, reds, leaves, provenance)
    ids = partition(leaves)[idx]
    receipt = {"schema": "canonical650k-leaf-batch-v1", "provenance": provenance, "batch": idx,
               "heaps": ids, "foundation_sha256": sha(args.foundation / "foundation.json"),
               "entries": [], "kernel_verified_batch": False, "official_acceptance": False}
    objdir = r.directory(project / OBJ / "OMAReductions")
    stems = [v["result_module"].split(".")[1] for v in reds]
    with r.isolate_objects(objdir, stems):
        r.copy_objects(args.foundation / "objects", objdir, installed)
        try:
            for heap in ids:
                entry = check_leaf(r, project, args.inputs, here / f"leaf-{heap}", leaves[heap])
                receipt["entries"].append(entry)
                r.write_json(here / "receipt.json", receipt)
            need(all(r.fingerprint(objdir / name) == value for name, value in installed.items()),
                 "foundation objects changed during verification")
            receipt["kernel_verified_batch"] = True
        except Exception as exc:
            receipt["error"] = str(exc)
            raise
        finally:
            r.write_json(here / "receipt.json", receipt)
            print(json.dumps({"batch": idx, "verified": receipt["kernel_verified_batch"],
                              "completed": [entry["heap"] for entry in receipt["entries"]]}, sort_keys=True), flush=True)


def collect(r, args, reds, leaves, provenance):
    check_foundation(r, args.foundation, args.inputs, reds, leaves, provenance)
    foundation_hash = sha(args.foundation / "foundation.json")
    r.strict_names(args.receipts, [f"batch-{i:02d}" for i in range(N)])
    hashes, entries = [], []
    batches = partition(leaves)
    for idx, ids in enumerate(batches):
        batch = args.receipts / f"batch-{idx:02d}"
        r.strict_names(batch, ["receipt.json"] + [f"leaf-{k}" for k in ids])
        data = r.read_json(batch / "receipt.json")
        need(set(data) == {"schema", "provenance", "batch", "heaps", "foundation_sha256", "entries",
                           "kernel_verified_batch", "official_acceptance"} and
             data["schema"] == "canonical650k-leaf-batch-v1" and data["provenance"] == provenance and
             type(data["batch"]) is int and data["batch"] == idx and data["heaps"] == ids and
             data["foundation_sha256"] == foundation_hash and data["kernel_verified_batch"] is True and
             data["official_acceptance"] is False and [v["heap"] for v in data["entries"]] == ids,
             f"wrong or incomplete batch {idx}")
        hashes.append(sha(batch / "receipt.json"))
        for entry in data["entries"]:
            heap = entry["heap"]
            need(type(heap) is int, "invalid heap type")
            audit_leaf(r, args.inputs, batch / f"leaf-{heap}", leaves[heap], entry)
            entries.append({"heap": heap, "target": entry["target"], "source": entry["source"],
                            "guard": entry["guard"], "source_seconds": entry["source_check"]["elapsed_seconds"],
                            "import_seconds": entry["import_check"]["elapsed_seconds"],
                            "axioms": entry["import_check"]["axioms"]})
    need(len(hashes) == len(set(hashes)) == N and len(entries) == len(leaves) == 56 and
         {e["heap"] for e in entries} == leaves.keys(), "incomplete final coverage")
    result = {"schema": "canonical650k-leaf-collection-v1", "provenance": provenance,
              "scope": "All 56 proposed terminal proofs, each checked at its exact staged reduction target and literal board statement.",
              "kernel_verified_all_56_candidate_leaves": True, "terminal_count": 56,
              "composed_parent_checked_by_this_run": False, "official_acceptance": False,
              "registered_new_reductions": 0, "foundation_sha256": foundation_hash,
              "batch_receipt_sha256": hashes, "leaves": sorted(entries, key=lambda v: v["heap"])}
    r.write_json(args.output / "result.json", result)
    print(json.dumps(result, sort_keys=True), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    subs = parser.add_subparsers(dest="action", required=True)
    p = subs.add_parser("unpack")
    p.add_argument("--archive", required=True, type=Path)
    p.add_argument("--output", required=True, type=Path)
    for name in ["foundation", "batch", "collect"]:
        p = subs.add_parser(name)
        for flag in ["inputs", "auditor", "output"]:
            p.add_argument("--" + flag, required=True, type=Path)
        if name != "collect":
            p.add_argument("--project", required=True, type=Path)
        if name == "foundation":
            p.add_argument("--catalog", required=True, type=Path)
        else:
            p.add_argument("--foundation", required=True, type=Path)
        if name == "batch":
            p.add_argument("--batch", required=True, type=int)
        if name == "collect":
            p.add_argument("--receipts", required=True, type=Path)
    args = parser.parse_args()
    for key, value in vars(args).items():
        if isinstance(value, Path):
            setattr(args, key, value.resolve())
    if args.action == "unpack":
        unpack(args.archive, args.output)
        return
    r = core(args.auditor)
    reds, leaves = inventory(r, args.inputs)
    args.output.mkdir(parents=True, exist_ok=False)
    tasks = {"foundation": foundation, "batch": do_batch, "collect": collect}
    tasks[args.action](r, args, reds, leaves, origin(r))


if __name__ == "__main__":
    main()
