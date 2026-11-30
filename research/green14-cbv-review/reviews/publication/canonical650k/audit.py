#!/usr/bin/env python3
"""Independently audit immutable case partitions and their actual CI artifact.

Python standard library only; does not invoke Lean or accept its result on trust
from a workflow status. The separate evidence checks bind the actual logs to the
precisely reviewed source and import guards. This is not an official OMA verdict.
"""
from pathlib import Path
from fractions import Fraction
from collections import Counter
import hashlib
import itertools
import json
import re
import zipfile

ROOT = Path(__file__).resolve().parent
HEAD = "f4337476f16876b09955d0c810c461948a30b489"
PARENT = "Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1"
PARENT_DECL = "OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1.H1"
EXPECTED_ZIP = "4fb9e83c0bce8bff7d02513b4c0e3024bef7e611ad5e67817819ed583d5c8458"
EXPECTED_MANIFEST = "5700f7ddafba74a0895f471af995737e117394046964de5cf41eae1591421ea0"
FLAGS = ["lake", "env", "lean", "-j1", "-DElab.async=false", "-M10000"]
BASE_ARGS = ["h108", "h112", "gap", "noRed", "noBlue"]
QUANTIFIER = "∀ r : Fin 217 → Bool,"
LITERAL = re.compile(r"^r \(Fin\.ofNat 217 (\d+)\) = (true|false) → ?")
DEF = re.compile(r"def (H\d+) : Prop :=\n(.*?)(?=\n\ndef |\n\ntheorem main)", re.S)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def fingerprint(data):
    return {"bytes": len(data), "sha256": sha(data)}


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def flat(text):
    return " ".join(text.split())


def require(condition, message):
    if not condition:
        raise ValueError(message)


def declaration_parts(body, canonical_tail):
    text = flat(body)
    require(text.startswith(QUANTIFIER), "changed coloring quantifier")
    text = text[len(QUANTIFIER):].strip()
    prefix = []
    while match := LITERAL.match(text):
        point = int(match[1])
        require(0 <= point < 217, "Fin.ofNat color point wraps")
        require(point not in [p for p, _ in prefix], "duplicate premise point")
        prefix.append((point, match[2] == "true"))
        text = text[match.end():]
    require(text == canonical_tail, "changed exact original hypotheses or conclusion")
    return prefix


def main():
    metadata = json.loads((ROOT / "metadata.json").read_text())
    manifest = json.loads((ROOT / "manifest.json").read_text())
    require(metadata["head"] == HEAD, "wrong immutable source")
    require(metadata["run"]["id"] == 46369863443 and metadata["run"]["conclusion"] == "success", "wrong completed run")
    require(metadata["job"]["id"] == 141683952525 and metadata["job"]["run_id"] == 46369863443 and metadata["job"]["conclusion"] == "success", "wrong completed job")
    checkout = (ROOT / "actual" / "job_checkout_excerpt.log").read_text()
    require("git log -1 --format=%H" in checkout and HEAD in checkout and EXPECTED_ZIP in checkout, "job checkout or upload binding absent")
    require(manifest["registered_parent"] == PARENT, "wrong root")
    rows = manifest["reductions"]
    require(len(rows) == 19 and len(manifest["terminals"]) == 56, "wrong inventory")
    for entry in metadata["source_index"]:
        require(git_blob((ROOT / entry["path"]).read_bytes()) == entry["git_blob"],
                "Git source binding changed: " + entry["path"])
    parent = (ROOT / "registered_parent.lean").read_bytes()
    require(git_blob(parent) == "3c13ae02855a990d0a05c3d0dac4b8d1aaae58c6", "wrong registered parent")
    parent_defs = dict(DEF.findall(parent.decode()))
    canonical = flat(parent_defs["H1"])
    require(canonical.startswith(QUANTIFIER), "unexpected registered quantifier")
    canonical_tail = canonical[len(QUANTIFIER):].strip()
    require(declaration_parts(parent_defs["H1"], canonical_tail) == [], "root has added premises")

    # Every H body is reconstructed from the registered H1 with only a finite
    # ordered list of color literals inserted. All other tokens are preserved.
    statements = {PARENT_DECL: parent_defs["H1"]}
    prefixes = {PARENT_DECL: []}
    child_inventory = {}
    binary_nodes = {}
    group_results = []
    covered_calls = 0
    total_truth_assignments = 0
    guards = []
    for row in rows:
        source_bytes = (ROOT / "sources" / (row["reduction"] + ".lean")).read_bytes()
        require(fingerprint(source_bytes) == {"bytes": row["source_bytes"], "sha256": row["source_sha256"]}, "source manifest mismatch")
        source = source_bytes.decode()
        ns = "OMA.R_" + row["reduction"].replace(".", "_")
        require(row["result_module"] == ns.replace("OMA.", "OMAReductions."), "bad result module")
        require(row["target"] + ".R1" == row["reduction"], "wrong target reduction path")
        require(row["parent_proposition"] in statements, "missing ancestor or dependency cycle")
        require(row["import_module"] == row["parent_proposition"].rsplit(".", 1)[0].replace("OMA.", "OMAReductions."), "import is not immediate parent")
        intro_header = "import " + row["import_module"] + "\nimport Mathlib\n\nnamespace " + ns + "\n\n"
        require(source.startswith(intro_header) and source.endswith("\nend " + ns + "\n"), "unexpected source wrapper")
        definitions = DEF.findall(source)
        k = len(definitions)
        require(2 <= k <= 4 and [h for h, _ in definitions] == ["H" + str(i + 1) for i in range(k)], "invalid child arity/order")
        require(list(row["children"]) == [h for h, _ in definitions], "manifest child order differs")
        definition_text = "\n\n".join("def " + h + " : Prop :=\n" + b for h, b in definitions)
        main_type = " → ".join([h for h, _ in definitions] + [row["parent_proposition"]])
        theorem_header = "theorem main : " + main_type + " := by\n"
        pre = intro_header + definition_text + "\n\n" + theorem_header
        require(source.startswith(pre), "extra declaration or altered theorem type")
        proof = source[len(pre): -len("\nend " + ns + "\n")].rstrip("\n")
        require(source == pre + proof + "\n\nend " + ns + "\n", "extra source commands")
        require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", source), "forbidden declaration or evaluator")
        parent_prefix = prefixes[row["parent_proposition"]]
        child_prefixes = {}
        for h, body in definitions:
            entry = row["children"][h]
            require(entry["decl"] == ns + "." + h and entry["path"] == row["reduction"] + "." + h, "wrong child identity")
            require(entry["decl"] not in statements, "duplicate child declaration")
            require(len(body) == entry["statement_characters"] and len(body) <= 2000, "oversize or changed child body")
            prefix = declaration_parts(body, canonical_tail)
            require(prefix[:len(parent_prefix)] == parent_prefix and len(prefix) > len(parent_prefix), "lost or reordered inherited color premise")
            statements[entry["decl"]] = body
            prefixes[entry["decl"]] = prefix
            child_prefixes[h] = prefix
            require(entry["heap"] not in child_inventory, "duplicate child heap")
            child_inventory[entry["heap"]] = {**entry, "prefix": prefix}

        # Fully parse the restricted actual proof syntax, including indentation,
        # both branches of every by_cases, and the ordered proof arguments.
        lines = proof.splitlines()
        expected_intro = ["useH" + str(i + 1) for i in range(k)] + ["r"] + ["p" + str(p) for p, _ in parent_prefix] + BASE_ARGS
        require(lines[0] == "  intro " + " ".join(expected_intro), "intro changes original premise scope")
        used = []
        local_points = set()

        def parse(index, indent, bullet, prefix, heap, branch_vars):
            nonlocal covered_calls
            prefix_text = " " * indent + ("· " if bullet else "")
            require(index < len(lines) and lines[index].startswith(prefix_text), "missing or misindented case")
            action = lines[index][len(prefix_text):]
            require(action and not action.startswith(" "), "unparsed indentation")
            case = re.fullmatch(r"by_cases b(\d+) : r \(Fin\.ofNat 217 (\d+)\) = true", action)
            if case:
                point = int(case[1])
                require(point == int(case[2]) and 0 <= point < 217, "mismatched branch variable")
                require(point not in dict(prefix), "already fixed branch point")
                require(heap not in binary_nodes, "duplicate global binary split")
                binary_nodes[heap] = {"point": point, "prefix": prefix}
                local_points.add(point)
                child_indent = indent + (2 if bullet else 0)
                left, after = parse(index + 1, child_indent, True, prefix + [(point, True)], 2 * heap + 1, {**branch_vars, point: True})
                right, after = parse(after, child_indent, True, prefix + [(point, False)], 2 * heap + 2, {**branch_vars, point: False})
                return ("case", point, left, right), after
            call = re.fullmatch(r"exact use(H\d+) r (.+)", action)
            require(call is not None, "unexpected proof command: " + action)
            h = call[1]
            require(h in child_prefixes and h not in used, "wrong or repeated child invocation")
            used.append(h)
            require(prefix == child_prefixes[h], "case path does not imply exact child premises")
            require(heap == row["children"][h]["heap"], "child heap differs from actual proof tree")
            tokens = re.findall(r"\(Bool\.eq_false_iff\.mpr b\d+\)|[A-Za-z0-9_]+", call[2])
            require(" ".join(tokens) == call[2], "unparsed proof argument")
            expected = ["p" + str(p) for p, _ in parent_prefix]
            expected += ["b" + str(p) if red else "(Bool.eq_false_iff.mpr b" + str(p) + ")" for p, red in prefix[len(parent_prefix):]]
            expected += BASE_ARGS
            require(tokens == expected, "incorrect proof of a color or original premise")
            covered_calls += 1
            return ("leaf", h), index + 1

        tree, consumed = parse(1, 2, False, parent_prefix[:], row["heap"], {})
        require(consumed == len(lines) and set(used) == set(child_prefixes), "unconsumed proof or unused child")

        # Independently enumerate each small split's truth table. This confirms
        # exact-one child, including branches that query different color points.
        def evaluate(tree, assignment):
            if tree[0] == "leaf":
                return tree[1]
            return evaluate(tree[2] if assignment[tree[1]] else tree[3], assignment)

        assignment_count = 0
        for values in itertools.product((False, True), repeat=len(local_points)):
            assignment = dict(parent_prefix) | dict(zip(sorted(local_points), values))
            matching = [h for h, pref in child_prefixes.items() if all(assignment[p] == v for p, v in pref)]
            require(matching == [evaluate(tree, assignment)], "child propositions fail exhaustive disjoint partition")
            assignment_count += 1
        total_truth_assignments += assignment_count
        guard = (ROOT / "guards" / (row["reduction"] + ".lean.txt")).read_bytes()
        expected_guard = ("#check (_root_." + ns + ".main : " + " → ".join("_root_." + ns + "." + h for h, _ in definitions) + " → _root_." + row["parent_proposition"] + ")\n#print axioms _root_." + ns + ".main\n").encode()
        require(guard == expected_guard and sha(guard) == row["guard_sha256"], "guard not exact and root-qualified")
        guards.append(guard)
        group_results.append({"heap": row["heap"], "reduction": row["reduction"], "arity": k, "parent_color_premises": len(parent_prefix), "new_split_points": sorted(local_points), "truth_assignments_checked": assignment_count, "source_sha256": sha(source_bytes)})

    require(covered_calls == 74 and len(binary_nodes) == 55, "wrong total split coverage")
    require(Counter(r["arity"] for r in group_results) == {4: 17, 3: 2}, "wrong arity distribution")
    require({r["heap"] for r in rows} <= {0} | set(child_inventory), "orphan reduction")
    terminals = {t["heap"]: t for t in manifest["terminals"]}
    require(len(terminals) == 56, "duplicate terminal heap")
    require(set(terminals) == set(child_inventory) - {r["heap"] for r in rows}, "terminal set is not the complete unreduced frontier")
    terminal_results = []
    for heap, terminal in terminals.items():
        entry = child_inventory[heap]
        require(terminal["path"] == "proofs/" + entry["path"] + ".lean" and terminal["target"] == entry["decl"], "terminal path or declaration changed")
        require(terminal["parent_import"] == terminal["target"].rsplit(".", 1)[0].replace("OMA.", "OMAReductions."), "terminal canonical import mismatch")
        require(terminal["assumptions"] == [{"point": p, "red": red} for p, red in entry["prefix"]], "terminal premise vector changed")
        require(sha(statements[entry["decl"]].strip().encode()) == terminal["conditional_statement_sha256"], "terminal conditional statement hash mismatch")
        terminal_results.append({"heap": heap, "target": terminal["target"], "premises": terminal["assumptions"], "statement_sha256": terminal["conditional_statement_sha256"]})

    # Binary decision-tree induction: each internal node has exactly two
    # children, every path starts at root, and exactly the advertised leaves end
    # the tree. Thus every Boolean coloring reaches one and only one terminal.
    visited = set()
    def walk(heap, expected_prefix):
        require(heap not in visited, "cycle or shared binary node")
        visited.add(heap)
        if heap in terminals:
            require(expected_prefix == child_inventory[heap]["prefix"], "global terminal prefix differs")
            return
        require(heap in binary_nodes and binary_nodes[heap]["prefix"] == expected_prefix, "global partition has a hole or inconsistent prefix")
        point = binary_nodes[heap]["point"]
        walk(2 * heap + 1, expected_prefix + [(point, True)])
        walk(2 * heap + 2, expected_prefix + [(point, False)])
    walk(0, [])
    require(visited == set(binary_nodes) | set(terminals), "unreachable node")
    kraft = sum(Fraction(1, 2 ** len(child_inventory[h]["prefix"])) for h in terminals)
    require(kraft == 1, "terminal measure not full")
    for left, right in itertools.combinations(terminals, 2):
        a, b = dict(child_inventory[left]["prefix"]), dict(child_inventory[right]["prefix"])
        require(any(a[p] != b[p] for p in a.keys() & b.keys()), "two terminals are compatible")

    # Authenticate actual downloaded evidence, not the UI's green status alone.
    artifact = (ROOT / "actual" / "artifact.zip").read_bytes()
    require(len(artifact) == 26868 and sha(artifact) == EXPECTED_ZIP, "artifact ZIP digest mismatch")
    artifact_metadata = metadata["artifact"]
    require(artifact_metadata["id"] == 15354865307 and artifact_metadata["digest"] == "sha256:" + EXPECTED_ZIP, "artifact metadata mismatch")
    require(artifact_metadata["workflow_run"]["id"] == 46369863443 and artifact_metadata["workflow_run"]["head_sha"] == HEAD, "artifact belongs to another run")
    with zipfile.ZipFile(ROOT / "actual" / "artifact.zip") as archive:
        require(len(archive.namelist()) == len(set(archive.namelist())) == 24, "unexpected artifact inventory")
        for name in archive.namelist():
            require((ROOT / "actual" / name).read_bytes() == archive.read(name), "extracted evidence differs from ZIP")
    actual = ROOT / "actual" / "canonical650k-result"
    actual_manifest = (actual / "manifest.json").read_bytes()
    require(sha(actual_manifest) == EXPECTED_MANIFEST and json.loads(actual_manifest) == manifest, "run checked another manifest")
    result = json.loads((actual / "result.json").read_text())
    require(result["run_id"] == "46369863443" and result["run_head"] == HEAD, "result source binding mismatch")
    require(result["manifest_sha256"] == EXPECTED_MANIFEST and result["original_reduction_blob"] == git_blob(parent), "wrong original premise source")
    require(result["formal_conjectures_commit"] == "9097e2f90e66d2f6244209cb1c07f7120d17ec53" and result["mathlib_commit"] == "0df444a360eaa60ab8c11dca51a86af692955474", "wrong pinned environment")
    require(result["runner"] == fingerprint((ROOT / "run_canonical650k_check.py").read_bytes()), "runner differs from reviewed source")
    require(result["auditor_sha256"] == sha((ROOT / "run_kernel_batch.py").read_bytes()) == "188f01ef6bb19ba659912509235b7eab0a3ccc06b0395a94acc628c520f8b4e4", "auditor differs")
    require(result["kernel_verified_reductions"] is True and result["official_acceptance"] is False and result["registered_new_reductions"] == 0 and result["terminal_proofs_checked"] == 0 and result["candidate_terminal_count"] == 56, "incorrect result scope")
    require(len(result["reductions"]) == 19, "not all source implications checked")
    require("version 4.33.1," in (ROOT / "actual" / "canonical650k-lean-version.txt").read_text(), "wrong Lean version")

    def audit_axioms(log, decl):
        require(not re.search(r"\berror:|\bsorryAx\b", log, re.I), "error or admission in actual log")
        require(re.search(r"(?m)^" + re.escape(decl) + r"\s*:", log), "no actual type guard output")
        reports = re.findall(r"(?m)^'" + re.escape(decl) + r"' depends on axioms: \[([^\]]*)\]$", log)
        require(len(reports) == 1, "missing or repeated actual axiom report")
        names = [x.strip() for x in reports[0].split(",") if x.strip()]
        require(names == ["propext"], "unexpected actual transitive axioms")
        return names

    combined = b"".join(("import " + row["result_module"] + "\n").encode() for row in rows) + b"\n" + b"".join(g + b"\n" for g in guards)
    require((actual / "Canonical650kCombinedGuard.lean").read_bytes() == combined, "combined guard omits or changes an implication")
    final = result["combined_import"]
    require(final["guard"] == fingerprint(combined) and final["exit_code"] == 0 and final["timeout_seconds"] == 300, "combined guard failed")
    require(final["command"] == FLAGS + ["Canonical650kCombinedGuard.lean"], "unexpected combined guard command")
    combined_log = (actual / "logs" / "combined-import.log").read_bytes()
    require(fingerprint(combined_log) == final["log"], "combined log digest mismatch")
    require(set(final["declaration_axioms"]) == {r["result_module"].replace("OMAReductions.", "OMA.") + ".main" for r in rows}, "combined axiom coverage differs")
    for i, (row, checked, guard) in enumerate(zip(rows, result["reductions"], guards, strict=True)):
        decl = row["result_module"].replace("OMAReductions.", "OMA.") + ".main"
        stem = row["result_module"].split(".")[1]
        require(checked["declaration"] == decl and checked["module"] == row["result_module"] and checked["heap"] == row["heap"], "wrong checked reduction")
        require(checked["source"] == {"sha256": row["source_sha256"], "bytes": row["source_bytes"]} and checked["guard_sha256"] == sha(guard), "checked source or guard differs")
        probe = ("import " + row["result_module"] + "\n\n").encode() + guard
        require(checked["import_probe"] == fingerprint(probe), "wrong individual imported guard")
        expected_commands = [FLAGS + ["-o", ".lake/build/lib/lean/OMAReductions/" + stem + ".olean", "OMAReductions/" + stem + ".lean"], FLAGS + [f"Canonical650kProbe{i:02d}.lean"]]
        require(checked["lean_commands"] == expected_commands and checked["exit_code"] == 0 and checked["timeout_seconds"] == 300, "wrong or failed Lean invocation")
        log = (actual / "logs" / f"reduction-{i:02d}.log").read_bytes()
        require(fingerprint(log) == checked["log"], "individual log digest mismatch")
        require(log.decode().count("Lean process exit=0") == 2, "source and fresh-import processes did not both succeed")
        for command in expected_commands:
            require("+ " + " ".join(command) in log.decode(), "actual log omitted a checked invocation")
        require(audit_axioms(log.decode(), decl) == checked["axioms"] == final["declaration_axioms"][decl] == audit_axioms(combined_log.decode(), decl), "individual and combined axiom reports differ")
        require(stem + ".olean" in checked["objects"] and checked["objects"][stem + ".olean"]["bytes"] > 0, "missing reported compiled object")

    report = {
        "schema": "independent-canonical650k-review-v1",
        "reviewed_head": HEAD,
        "registered_exact_target": PARENT_DECL,
        "source_coverage": "PASS",
        "actual_diagnostic_evidence": "PASS",
        "canonical_body_unchanged_after_removing_color_prefix": True,
        "reductions": 19,
        "child_definitions": 74,
        "arity_distribution": {"3": 2, "4": 17},
        "binary_splits": 55,
        "terminal_leaves": 56,
        "locally_exhaustive_truth_assignments_checked": total_truth_assignments,
        "terminal_pairwise_disjoint_pairs_checked": 1540,
        "terminal_prefix_lengths": [min(len(child_inventory[h]["prefix"]) for h in terminals), max(len(child_inventory[h]["prefix"]) for h in terminals)],
        "terminal_partition_measure": str(kraft),
        "max_child_statement_characters": max(len(statements[c["decl"]]) for c in child_inventory.values()),
        "max_reduction_bytes": max(r["source_bytes"] for r in rows),
        "actual_run_id": 46369863443,
        "actual_job_id": 141683952525,
        "actual_artifact_id": 15354865307,
        "actual_artifact_bytes": len(artifact),
        "actual_artifact_sha256": sha(artifact),
        "individual_sources_and_fresh_import_guards_passed": 19,
        "combined_exact_root_qualified_guards_passed": 19,
        "actual_transitive_axioms_each_implication": ["propext"],
        "source_plus_import_seconds_range": [min(r["elapsed_seconds"] for r in result["reductions"]), max(r["elapsed_seconds"] for r in result["reductions"])],
        "combined_import_seconds": final["elapsed_seconds"],
        "per_source_plus_import_timeout_seconds": 300,
        "lean_memory_megabytes": 10000,
        "whole_job_timeout_minutes": 45,
        "registered_new_reductions": 0,
        "terminal_proofs_checked_in_this_run": 0,
        "official_acceptance": False,
        "no_local_lean_compilation_performed": True,
        "object_bytes_in_artifact": False,
        "object_evidence_limit": "Per-object fingerprints are reported by the checked runner; this small artifact contains logs and source guards, not .olean files.",
        "conclusion": "All 19 exact conditional implications are kernel checked and source audited. Their 56 child leaves form an exhaustive disjoint partition of the registered gap-112 H1. This does not prove the terminal leaves or register any reduction.",
        "publication_obligation": "Owner must submit/register these exact semantic reductions under unchanged gates, and supply accepted ordinary one-file proofs for all 56 exact terminal declarations. Independently verified terminal2044 is outside this run and review.",
        "immutable_source_url": "https://github.com/tharunekam/open-math-agents/tree/" + HEAD + "/research/math-fleet/workers/w04/diagnostics/canonical650k",
        "actual_run_url": "https://github.com/tharunekam/open-math-agents/actions/runs/46369863443",
        "groups": group_results,
        "terminal_frontier": sorted(terminal_results, key=lambda x: x["heap"]),
    }
    (ROOT / "REVIEW.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({key: value for key, value in report.items() if key not in {"groups", "terminal_frontier"}}, indent=2))


if __name__ == "__main__":
    main()
