#!/usr/bin/env python3
"""Audit a pinned packet of literal intermediate-proof interfaces, offline.

This is a source-composition review, not Lean, a GitHub membership check, or an
admission decision. Only the conservative interface grammar below is supported.
Exit 0: source closure established; 3: not established; 2: invalid input.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import sys

REPOSITORY = "tharunekam/open-math-agents"
ID = re.compile(r"[A-Za-z0-9_-]+(?:\.[A-Za-z0-9_-]+)*\Z")
STEP = re.compile(r"(.+)\.R([0-9]{1,2})\.H([1-4])\Z")
REDUCTION = re.compile(r"(.+)\.R([0-9]{1,2})\Z")
DECL = re.compile(r"(?m)^[ \t]*(?:(?:noncomputable|private|protected|unsafe)\s+)*(theorem|lemma|def|abbrev|opaque|constant|inductive|structure|class|instance)\s+([A-Za-z_][A-Za-z0-9_.]*)(?=[\s:(])")
SCOPE = re.compile(r"(?m)^[ \t]*(namespace|section|end|variable|variables)\b([^\n]*)")
TOKEN = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*|→|->|[^\s]")


class AuditError(ValueError):
    """Malformed, mismatched, or unsupported evidence."""


def require(condition, message):
    if not condition:
        raise AuditError(message)


def step_constant(target):
    require(isinstance(target, str) and ID.fullmatch(target), "invalid target ID")
    match = STEP.fullmatch(target)
    require(match is not None, "only literal intermediate targets are supported")
    return namespace(target.rsplit(".H", 1)[0]) + ".H" + match[3]


def namespace(reduction):
    return "OMA.R_" + re.sub(r"[^A-Za-z0-9]", "_", reduction)


def hash_bytes(raw):
    return {
        "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
        "sha256": hashlib.sha256(raw).hexdigest(),
    }


def mask_noncode(source):
    """Preserve offsets/newlines while masking nested comments and strings."""
    out = list(source)
    i, depth, quoted = 0, 0, False
    while i < len(source):
        replacement = " "
        if depth:
            n = 2 if source.startswith(("/-", "-/"), i) else 1
            if source.startswith("/-", i):
                depth += 1
            elif source.startswith("-/", i):
                depth -= 1
        elif quoted:
            replacement = "§"
            n = 2 if source[i] == "\\" and i + 1 < len(source) else 1
            if source[i] == '"':
                quoted = False
        elif source.startswith("--", i):
            end = source.find("\n", i)
            n = (len(source) if end < 0 else end) - i
        elif source.startswith("/-", i):
            depth, n = 1, 2
        elif source[i] == '"':
            # Raw strings use a different terminator; refuse rather than guess.
            require(not re.search(r"\br#*$", source[:i]), "unsupported raw string")
            quoted, n = True, 1
            replacement = "§"
        else:
            i += 1
            continue
        # String tokens must not disappear from an interface. Keep a nonspace
        # sentinel so `: Target "extra"` cannot become the accepted `: Target`.
        for j in range(i, i + n):
            if out[j] != "\n":
                out[j] = replacement
        i += n
    require(depth == 0 and not quoted, "unterminated comment or string")
    return "".join(out)


def declarations(source):
    """Track ordinary namespace/section scopes; refuse context-dependent targets."""
    clean = mask_noncode(source)
    require("`" not in clean, "unsupported Lean quotation")
    require("@[" not in clean and "«" not in clean and "»" not in clean,
            "unsupported attributed declaration or quoted identifier")
    require(not re.search(r"\b(?:sorry|admit|axiom|native_decide)\b", clean),
            "source contains a forbidden proof escape")
    require(not re.search(r"\b(?:unsafe|macro|macro_rules|syntax|elab|elab_rules|initialize|builtin_initialize|declare_syntax_cat|notation|infix|infixl|infixr|prefix|postfix|alias|export)\b|(?m:^\s*#)", clean),
            "unsupported executable or grammar-extending command")
    recognized = {m.start(1) for m in DECL.finditer(clean)}
    declaration_words = re.finditer(r"(?<![A-Za-z0-9_.])(?:theorem|lemma|def|abbrev|opaque|constant|constants|inductive|structure|class|instance)\b", clean)
    require(all(m.start() in recognized for m in declaration_words),
            "unsupported declaration spelling or prefix")
    events = sorted([(m.start(), "scope", m) for m in SCOPE.finditer(clean)] +
                    [(m.start(), "decl", m) for m in DECL.finditer(clean)])
    scopes = []
    global_variables = False
    found = []
    for _, kind, match in events:
        if kind == "scope":
            command, name = match[1], match[2].strip()
            if command in ("variable", "variables"):
                if scopes:
                    scopes[-1][2] = True
                else:
                    global_variables = True
            elif command in ("namespace", "section"):
                require((not name and command == "section") or
                        re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.]*", name), "unsupported scope syntax")
                scopes.append([command, name, False])
            else:
                require(scopes and (not name or scopes[-1][1] == name), "unbalanced scope")
                scopes.pop()
            continue
        raw_name = match[2]
        scope_name = ".".join(s[1] for s in scopes if s[0] == "namespace")
        full_name = raw_name.removeprefix("_root_.") if raw_name.startswith("_root_.") else ".".join(filter(None, (scope_name, raw_name)))
        next_decl = DECL.search(clean, match.end())
        end = next_decl.start() if next_decl else len(clean)
        assignment = clean.find(":=", match.end(), end)
        header = clean[match.end():assignment] if assignment >= 0 else None
        found.append({"kind": match[1], "name": full_name, "header": header,
                      "private": bool(re.search(r"\bprivate\b", match[0])),
                      "lexical_namespace": scope_name,
                      "context_variables": global_variables or any(s[2] for s in scopes)})
    require(not scopes, "unclosed scope")
    return clean, found


def literal_interface(decls, name, expected, kind, lexical_namespace):
    matches = [d for d in decls if d["name"] == name]
    require(len(matches) == 1, "missing or duplicate declaration: " + name)
    decl = matches[0]
    require(decl["lexical_namespace"] == lexical_namespace,
            "declaration is outside its expected lexical namespace: " + name)
    # Non-root-qualified references are resolved inside the current namespace
    # before Lean tries the global name. Refuse nearer declarations of the
    # expected target or any of its qualification prefixes.
    declared_names = {d["name"] for d in decls}
    scope_parts = lexical_namespace.split(".") if lexical_namespace else []
    for term in expected:
        if not term.startswith("OMA."):
            continue
        term_parts = term.split(".")
        for depth in range(1, len(scope_parts) + 1):
            scope_prefix = ".".join(scope_parts[:depth])
            for length in range(1, len(term_parts) + 1):
                candidate = scope_prefix + "." + ".".join(term_parts[:length])
                require(candidate not in declared_names, "qualified target is shadowed: " + candidate)
    require(decl["kind"] == kind and not decl["private"] and not decl["context_variables"], "unsupported declaration context: " + name)
    require(decl["header"] is not None, "missing declaration assignment: " + name)
    header = ["→" if t == "->" else t for t in TOKEN.findall(decl["header"])]
    wanted = [":"]
    for index, term in enumerate(expected):
        if index:
            wanted.append("→")
        wanted.append(term)
    require(header == wanted, "literal interface mismatch: " + name)


def compute_closure(proofs, reductions):
    """Least fixed point: every child in one reduction is required (AND/OR)."""
    certificates = {target: {"target": target, "kind": "direct_source", "file": path, "round": 0}
                    for target, path in sorted(proofs.items())}
    round_number = 0
    while True:
        additions = {}
        for edge in sorted(reductions, key=lambda x: x["id"]):
            target = edge["target"]
            if target in certificates or target in additions:
                continue
            if edge["children"] and all(child in certificates for child in edge["children"]):
                additions[target] = {"target": target, "kind": "reduction_source", "file": edge["file"],
                                     "reduction": edge["id"], "children": edge["children"], "round": round_number + 1}
        if not additions:
            break
        certificates.update(additions)
        round_number += 1
    return certificates


def audit(manifest, base):
    require(isinstance(manifest, dict) and type(manifest.get("schema_version")) is int and
            manifest["schema_version"] == 1, "unsupported manifest schema")
    require(manifest.get("repository") == REPOSITORY, "repository scope mismatch")
    commit = manifest.get("source_commit")
    require(isinstance(commit, str) and re.fullmatch(r"[0-9a-f]{40}", commit), "invalid source commit")
    target = manifest.get("target_id")
    step_constant(target)
    files = manifest.get("files")
    require(isinstance(files, list) and files, "manifest must contain source files")
    base = Path(base).resolve()
    seen_paths, seen_local, constants = set(), set(), {}
    proofs, reductions, identities = {}, [], []

    def register(identifier):
        constant = step_constant(identifier)
        require(constant not in constants or constants[constant] == identifier,
                "target IDs collide after Lean sanitization")
        constants[constant] = identifier
        return constant

    register(target)
    for item in files:
        require(isinstance(item, dict), "file record must be an object")
        path, local = item.get("repository_path"), item.get("local_file")
        require(isinstance(path, str) and isinstance(local, str), "missing file paths")
        for value in (path, local):
            parts = PurePosixPath(value)
            require(value and not parts.is_absolute() and ".." not in parts.parts and "\\" not in value and "\0" not in value,
                    "unsafe relative file path")
        require(path not in seen_paths and local not in seen_local, "duplicate file record")
        seen_paths.add(path)
        seen_local.add(local)
        resolved = (base / local).resolve()
        require(resolved.is_relative_to(base), "local file escapes packet directory")
        raw = resolved.read_bytes()
        hashes = hash_bytes(raw)
        require(all(item.get(k) == v for k, v in hashes.items()), "source hash mismatch: " + path)
        clean, decls = declarations(raw.decode("utf-8"))
        proof_match = re.fullmatch(r"proofs/(.+)\.lean", path)
        red_match = re.fullmatch(r"reductions/(.+)\.lean", path)
        if proof_match:
            identifier = proof_match[1]
            constant = register(identifier)
            literal_interface(decls, "OMA.solution", [constant], "theorem", "")
            reduction_id = identifier.rsplit(".H", 1)[0]
            proofs[identifier] = path
        elif red_match:
            reduction_id = red_match[1]
            match = REDUCTION.fullmatch(reduction_id)
            require(match is not None, "invalid reduction filename")
            parent = match[1]
            constant = register(parent)
            ns = namespace(reduction_id)
            hypotheses = [d for d in decls if re.fullmatch(re.escape(ns) + r"\.H[1-4]", d["name"])]
            count = len(hypotheses)
            require(2 <= count <= 4, "a reduction needs 2 to 4 hypotheses")
            require({d["name"] for d in hypotheses} == {ns + ".H" + str(i) for i in range(1, count + 1)},
                    "missing or duplicate hypothesis")
            for declaration in hypotheses:
                require(declaration["kind"] == "def" and not declaration["private"] and declaration["lexical_namespace"] == ns and
                        not declaration["context_variables"] and
                        declaration["header"] is not None and TOKEN.findall(declaration["header"]) == [":", "Prop"],
                        "unsupported hypothesis declaration")
            literal_interface(decls, ns + ".main", ["H" + str(i) for i in range(1, count + 1)] + [constant], "theorem", ns)
            children = [reduction_id + ".H" + str(i) for i in range(1, count + 1)]
            for child in children:
                register(child)
            reductions.append({"id": reduction_id, "target": parent, "children": children, "file": path})
            reduction_id = parent.rsplit(".H", 1)[0]
        else:
            raise AuditError("unsupported repository path: " + path)
        module = "OMAReductions." + namespace(reduction_id).removeprefix("OMA.")
        require(re.search(r"(?m)^import[ \t]+" + re.escape(module) + r"[ \t]*$", clean), "missing expected reduction import")
        identities.append({"repository_path": path, "local_file": local, "bytes": len(raw), **hashes})

    certificates = compute_closure(proofs, reductions)
    needed, pending = set(), [target]
    while pending:
        current = pending.pop()
        if current in needed or current not in certificates:
            continue
        needed.add(current)
        pending.extend(certificates[current].get("children", []))
    established = target in certificates
    return {
        "schema_version": 1, "repository": REPOSITORY, "source_commit": commit,
        "target_id": target, "target_constant": step_constant(target),
        "status": "source_closure_established" if established else "source_closure_not_established",
        "source_closure_established": established,
        "certificate": sorted((certificates[t] for t in needed), key=lambda x: (x["round"], x["target"])),
        "verified_files": sorted(identities, key=lambda x: x["repository_path"]),
        "direct_source_count": len(proofs), "reduction_source_count": len(reductions),
        "unclosed_targets": sorted({target, *[r["target"] for r in reductions],
                                    *[c for r in reductions for c in r["children"]]} - certificates.keys()),
        "evidence_stage": "offline_literal_source_review",
        "new_kernel_check_performed": False, "official_acceptance_claimed": False,
        "admission_authorized": False,
        "limits": ["Commit membership is supplied by the manifest; independently retrieve the pinned repository files.",
                   "This conservative interface reader is not Lean elaboration and does not audit imported axioms.",
                   "Failure to establish closure does not show that a target is open or eligible.",
                   "Refresh live source, complete reduction closure, competing PRs and ownership before development."],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    try:
        report = audit(json.loads(args.manifest.read_text(encoding="utf-8")), args.manifest.parent)
        code = 0 if report["source_closure_established"] else 3
    except (AuditError, OSError, UnicodeError, json.JSONDecodeError) as exc:
        report = {"schema_version": 1, "status": "invalid_input", "source_closure_established": False,
                  "new_kernel_check_performed": False, "official_acceptance_claimed": False,
                  "admission_authorized": False, "error": str(exc)}
        code = 2
    encoded = json.dumps(report, indent=2, sort_keys=True) + "\n"
    if args.output:
        args.output.write_text(encoded, encoding="utf-8")
    else:
        sys.stdout.write(encoded)
    return code


if __name__ == "__main__":
    raise SystemExit(main())
