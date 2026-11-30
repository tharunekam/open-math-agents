#!/usr/bin/env python3
"""Replay the pinned seven-label tree and emit explicit Lean strict cycles.

This generator is not part of the trusted proof.  The generated Lean source
uses only ordinary order/equality proofs; no graph algorithm is evaluated by
Lean and no native_decide or external result is imported into its kernel.
"""

from __future__ import annotations

import argparse
from collections import Counter, deque
from dataclasses import dataclass
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path


DIRECTORY = Path(__file__).resolve().parent.parent
CERTIFICATE = DIRECTORY / "W08SevenOrder-certificate.json"
SOURCE = DIRECTORY / "W08SevenOrder.lean"
CERTIFICATE_SHA256 = "1da42f62e7096fc99f6c1404f9be5ee4190d8d0e8606fc860799681c0574e422"
LABELS = tuple(range(1, 8))
TRIPLES = tuple(combinations(LABELS, 3))
FIVES = set(combinations(LABELS, 5))


def mask(triple):
    assert len(set(triple)) == 3
    return sum(2 ** (x - 1) for x in triple)


def digits(values):
    return "".join(map(str, values))


def label(value):
    return f"({value - 1} : Fin 7)"


def value(triple, expanded=False):
    a, b, c = triple
    if expanded:
        return f"r (2 ^ {a}.val + 2 ^ {b}.val + 2 ^ {c}.val)"
    return f"Value r {a} {b} {c}"


def choices(five):
    a, b, c, d, e = five
    return [((a, b, e), (a, c, d)), ((a, b, e), (b, c, d)),
            ((a, c, e), (b, c, d)), ((a, d, e), (b, c, d)),
            ((a, d, e), (b, c, e))]


@dataclass(frozen=True)
class Edge:
    source: tuple
    target: tuple
    strict: bool
    name: str
    forward: bool = True

    def proof(self):
        return self.name if self.forward else f"{self.name}.symm"


BASE = tuple(
    Edge(u, v, True, f"h_o_{digits(u)}_{digits(v)}")
    for u in TRIPLES for v in TRIPLES
    if u != v and all(a <= b for a, b in zip(u, v))
)


def witness(five, apex, branch):
    i, j, k, l = (x for x in five if x != apex)
    outer = tuple(sorted((apex, i, l)))
    inner = tuple(sorted((apex, j, k)))
    name = f"h_e_{branch}"
    equal = [Edge(outer, inner, False, name), Edge(inner, outer, False, name, False)]
    switches = []
    for other in LABELS:
        if other in five:
            continue
        out = tuple(sorted((other, i, l)))
        inn = tuple(sorted((other, j, k)))
        u, v = (out, inn) if apex < other else (inn, out)
        switches.append(Edge(u, v, True, f"h_s_{branch}_{other}"))
    return equal, switches


def shortest_strict_cycle(edges):
    """Choose a shortest directed cycle containing a strict edge.

    Equalities are represented by two directed edges.  This implementation
    does not use the checkpoint verifier's equality contraction/DAG test.
    """
    adjacency = {t: [] for t in TRIPLES}
    for edge in edges:
        adjacency[edge.source].append(edge)
    for outgoing in adjacency.values():
        outgoing.sort(key=lambda e: (e.target, e.name, not e.forward))
    found = []
    for first in edges:
        if not first.strict:
            continue
        queue = deque([first.target])
        paths = {first.target: []}
        while queue and first.source not in paths:
            vertex = queue.popleft()
            for edge in adjacency[vertex]:
                if edge.target in paths:
                    continue
                paths[edge.target] = paths[vertex] + [edge]
                queue.append(edge.target)
        if first.source in paths:
            cycle = [first] + paths[first.source]
            assert cycle[-1].target == cycle[0].source
            assert all(x.target == y.source for x, y in zip(cycle, cycle[1:]))
            found.append(cycle)
    if not found:
        return None
    return min(found, key=lambda c: (len(c), tuple(e.proof() for e in c)))


def replay(certificate):
    used = set()
    cycles = {}
    branches = {}

    def visit(key, history, edges):
        assert key not in used, ("repeated node", key)
        used.add(key)
        five = tuple(map(int, certificate[key]))
        assert five in FIVES, ("invalid five", key, five)
        assert five not in history, ("repeated five", key, five)
        for apex in five:
            branch = key + str(apex)
            equal, switches = witness(five, apex, branch)
            new_edges = edges + equal + switches
            cycle = shortest_strict_cycle(new_edges)
            branches[branch] = (five, apex, switches)
            if cycle is None:
                assert branch in certificate, ("missing compatible branch", branch)
                visit(branch, history + [five], new_edges)
            else:
                assert branch not in certificate, ("redundant incompatible branch", branch)
                cycles[branch] = cycle

    visit("", [], list(BASE))
    assert used == set(certificate), ("unreachable nodes", set(certificate) - used)
    assert len(used) == 42 and len(cycles) == 169
    assert max(map(len, cycles)) == 8
    return cycles, branches


def coord(expanded=False, indentation="  "):
    left = value(("a", "b", "c"), expanded)
    right = value(("d", "e", "f"), expanded)
    return ("∀ a b c d e f : Fin 7,\n" + indentation +
            "  a < b → b < c → d < e → e < f →\n" + indentation +
            "  a ≤ d → b ≤ e → c ≤ f → (a < d ∨ b < e ∨ c < f) →\n" + indentation +
            f"  {left} < {right}")


def crossing(expanded=False, indentation="  "):
    def v(*triple):
        return value(triple, expanded)
    return ("∀ a b i j k l : Fin 7,\n" + indentation +
            "  i < j → j < k → k < l →\n" + indentation +
            "  a ≠ i → a ≠ j → a ≠ k → a ≠ l →\n" + indentation +
            "  b ≠ i → b ≠ j → b ≠ k → b ≠ l →\n" + indentation +
            f"  {v('a','i','l')} = {v('a','j','k')} →\n" + indentation +
            f"  (b < a → {v('b','j','k')} < {v('b','i','l')}) ∧\n" + indentation +
            f"  (a < b → {v('b','i','l')} < {v('b','j','k')})")


def candidate_expression(expanded=False, negative=False):
    operator = "≠" if negative else "="
    joiner = " ∧\n    " if negative else " ∨\n    "
    return joiner.join(f"{value(u,expanded)} {operator} {value(v,expanded)}"
                      for u, v in choices(tuple("abcde")))


def ten_values(expanded=False):
    return "[" + ", ".join(value(t, expanded) for t in combinations("abcde", 3)) + "]"


def generate(certificate, cycles, branches):
    used_names = {e.name for cycle in cycles.values() for e in cycle}
    used_base = [e for e in BASE if e.name in used_names]
    lines = [
        "import Mathlib", "", "/-!",
        "# The finite seven-label order certificate",
        "",
        "UNCOMPILED until these exact bytes pass the hosted kernel check.",
        "Generated by hosted/generate_seven_order.py from the pinned same-fork JSON.",
        "Checkpoint: 4a70269a65ca7e854b93d099f917d0bc956a30c7.",
        "Certificate Git blob: 11d0c09dd327603335807f32e00eafa9f565abf7.",
        f"Certificate SHA256: {CERTIFICATE_SHA256}.",
        "Mathlib pin: 0df444a360eaa60ab8c11dca51a86af692955474; Lean 4.33.1.",
        "Original labels 1,...,7 are represented by Fin 7 labels 0,...,6.",
        "Each triple is its three-bit mask.  Every leaf is an explicit strict",
        "cycle of actual coordinate inequalities, selected equalities, and their",
        "single-crossing consequences.  The generator's graph computation is not",
        "trusted by the kernel: every emitted comparison has an ordinary proof.",
        f"Replay: 42 internal nodes, 169 leaves, depth at most 8; {len(used_base)} of 455",
        "coordinate-order edges are needed by the selected cycles.",
        "",
        "Only scalar order is asserted: the conic normalization, radius formula,",
        "and geometric realization of these hypotheses remain separate obligations.",
        "-/", "", "namespace W08SevenOrder", "",
        "def Value (r : ℕ → ℝ) (a b c : Fin 7) : ℝ :=",
        "  r (2 ^ a.val + 2 ^ b.val + 2 ^ c.val)", "",
        "def CoordinateOrder (r : ℕ → ℝ) : Prop :=", "  " + coord(), "",
        "def SingleCrossing (r : ℕ → ℝ) : Prop :=", "  " + crossing(), "",
        "def AllCandidateChoices (r : ℕ → ℝ) : Prop :=",
        "  ∀ a b c d e : Fin 7, a < b → b < c → c < d → d < e →",
        "    " + candidate_expression(), "",
        "def TenValues (r : ℕ → ℝ) (a b c d e : Fin 7) : List ℝ :=",
        "  " + ten_values(), "",
        "/-- The complete pinned decision tree, with one explicit strict cycle",
        "for every impossible continuation. -/",
        "theorem not_all_candidate_choices (r : ℕ → ℝ)",
        "    (hcoord : CoordinateOrder r) (hcross : SingleCrossing r) :",
        "    ¬ AllCandidateChoices r := by", "  intro choices", "",
    ]
    for edge in used_base:
        arguments = " ".join(label(x) for x in edge.source + edge.target)
        lines.extend([
            f"  have {edge.name} : r {mask(edge.source)} < r {mask(edge.target)} := by",
            f"    have h := hcoord {arguments}",
            "      (by decide) (by decide) (by decide) (by decide)",
            "      (by decide) (by decide) (by decide) (by decide)",
            f"    change r {mask(edge.source)} < r {mask(edge.target)} at h",
            "    exact h",
        ])
    lines.append("")

    def emit_node(key, indentation):
        prefix = " " * indentation
        five = tuple(map(int, certificate[key]))
        node_name = "root" if not key else key
        arguments = " ".join(label(x) for x in five)
        literal_choice = " ∨ ".join(f"r {mask(u)} = r {mask(v)}" for u, v in choices(five))
        lines.extend([
            prefix + f"-- Node {node_name}: original five {digits(five)}.",
            prefix + f"have h_split_{node_name} := choices {arguments}",
            prefix + "  (by decide) (by decide) (by decide) (by decide)",
            prefix + f"change {literal_choice} at h_split_{node_name}",
            prefix + f"rcases h_split_{node_name} with " +
            " | ".join(f"h_e_{key}{apex}" for apex in five),
        ])
        for apex in five:
            branch = key + str(apex)
            lines.append(prefix + "·")
            p = prefix + "  "
            i, j, k, l = (x for x in five if x != apex)
            for edge in branches[branch][2]:
                if edge.name not in used_names:
                    continue
                other = int(edge.name.rsplit("_", 1)[1])
                arguments = " ".join(label(x) for x in (apex, other, i, j, k, l))
                projection = "1" if other < apex else "2"
                lines.extend([
                    p + f"have {edge.name} : r {mask(edge.source)} < r {mask(edge.target)} := by",
                    p + f"  have hc := hcross {arguments}",
                    p + "    (by decide) (by decide) (by decide)",
                    p + "    (by decide) (by decide) (by decide) (by decide)",
                    p + f"    (by decide) (by decide) (by decide) (by decide) h_e_{branch}",
                    p + f"  have h := hc.{projection} (by decide)",
                    p + f"  change r {mask(edge.source)} < r {mask(edge.target)} at h",
                    p + "  exact h",
                ])
            if branch in certificate:
                emit_node(branch, indentation + 2)
            else:
                cycle = cycles[branch]
                start = mask(cycle[0].source)
                lines.extend([
                    p + f"-- Leaf {branch}: a strict cycle of {len(cycle)} edges.",
                    p + f"have hcycle : r {start} < r {start} := by",
                    p + "  calc",
                ])
                for index, edge in enumerate(cycle):
                    lhs = f"r {start}" if index == 0 else "_"
                    operator = "<" if edge.strict else "="
                    lines.append(p + f"    {lhs} {operator} r {mask(edge.target)} := {edge.proof()}")
                lines.append(p + f"exact (lt_irrefl (r {start})) hcycle")

    emit_node("", 2)
    lines.extend([
        "", "/-- Of the 45 unordered comparisons among these ten triples, exactly",
        "five are not coordinatewise comparable.  Excluding those five suffices. -/",
        "theorem five_nodup_of_no_candidate (r : ℕ → ℝ) (hcoord : CoordinateOrder r)",
        "    (a b c d e : Fin 7) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)",
        "    (hne : " + candidate_expression(negative=True) + ") :",
        "    (TenValues r a b c d e).Nodup := by",
        "  rcases hne with ⟨hne_0, hne_1, hne_2, hne_3, hne_4⟩",
    ])
    variables = tuple("abcde")
    lt_proofs = {(a, b): f"h{a}{b}" for a, b in zip(variables, variables[1:])}
    for distance in range(2, 5):
        for index in range(5 - distance):
            a, b, previous = variables[index], variables[index + distance], variables[index + distance - 1]
            name = f"h{a}{b}"
            lines.append(f"  have {name} : {a} < {b} := lt_trans {lt_proofs[a,previous]} {lt_proofs[previous,b]}")
            lt_proofs[a, b] = name
    triples = tuple(combinations(variables, 3))
    ne_proofs = {pair: f"hne_{i}" for i, pair in enumerate(choices(variables))}
    comparable = 0
    for left, right in combinations(triples, 2):
        if (left, right) in ne_proofs:
            assert not all(x <= y for x, y in zip(left, right))
            continue
        assert all(x <= y for x, y in zip(left, right))
        name = f"h_c_{digits(left)}_{digits(right)}"
        first_difference = next(i for i, (x, y) in enumerate(zip(left, right)) if x != y)
        lt_fact = lt_proofs[left[first_difference], right[first_difference]]
        strict = [f"Or.inl {lt_fact}", f"Or.inr (Or.inl {lt_fact})", f"Or.inr (Or.inr {lt_fact})"][first_difference]
        le_facts = ["le_rfl" if x == y else f"(le_of_lt {lt_proofs[x,y]})" for x, y in zip(left, right)]
        order_facts = [lt_proofs[left[0],left[1]], lt_proofs[left[1],left[2]],
                       lt_proofs[right[0],right[1]], lt_proofs[right[1],right[2]]]
        lines.extend([
            f"  have {name} : {value(left)} < {value(right)} :=",
            "    hcoord " + " ".join(left + right) + " " + " ".join(order_facts),
            "      " + " ".join(le_facts) + f" ({strict})",
        ])
        ne_proofs[left, right] = f"(ne_of_lt {name})"
        comparable += 1
    assert comparable == 40
    for index in range(9, -1, -1):
        tail = triples[index:]
        tail_list = "[" + ", ".join(map(value, tail)) + "]"
        nonmem = "List.not_mem_nil"
        for other in reversed(triples[index + 1:]):
            nonmem = f"(List.not_mem_cons_of_ne_of_not_mem {ne_proofs[triples[index],other]} {nonmem})"
        nodup_tail = "List.nodup_nil" if index == 9 else f"hn_{index + 1}"
        lines.extend([
            f"  have hn_{index} : {tail_list}.Nodup :=",
            f"    List.nodup_cons.mpr ⟨{nonmem}, {nodup_tail}⟩",
        ])
    lines.extend([
        "  exact hn_0", "",
        "/-- Coordinate order and single crossing force five ordered labels whose",
        "ten actual triple values are pairwise distinct. -/",
        "theorem exists_five_nodup (r : ℕ → ℝ)",
        "    (hcoord : CoordinateOrder r) (hcross : SingleCrossing r) :",
        "    ∃ a b c d e : Fin 7, a < b ∧ b < c ∧ c < d ∧ d < e ∧",
        "      (TenValues r a b c d e).Nodup := by",
        "  classical",
        "  by_contra hnone",
        "  apply not_all_candidate_choices r hcoord hcross",
        "  intro a b c d e hab hbc hcd hde",
        "  by_contra hchoice",
        "  have hne : " + candidate_expression(negative=True) + " := by",
        "    simpa only [not_or] using hchoice",
        "  exact hnone ⟨a, b, c, d, e, hab, hbc, hcd, hde,",
        "    five_nodup_of_no_candidate r hcoord a b c d e hab hbc hcd hde hne⟩",
        "", "end W08SevenOrder", "", "namespace W08SevenOrderGuards", "",
        "theorem not_all_candidate_choices_explicit (r : _root_.Nat → ℝ)",
        "    (hcoord : " + coord(True, "    ") + ")",
        "    (hcross : " + crossing(True, "    ") + ")",
        "    (choices : ∀ a b c d e : Fin 7, a < b → b < c → c < d → d < e →",
        "    " + candidate_expression(True) + ") : False :=",
        "  _root_.W08SevenOrder.not_all_candidate_choices r hcoord hcross choices", "",
        "theorem five_nodup_of_no_candidate_explicit (r : _root_.Nat → ℝ)",
        "    (hcoord : " + coord(True, "    ") + ")",
        "    (a b c d e : Fin 7) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)",
        "    (hne : " + candidate_expression(True, negative=True) + ") :",
        "    " + ten_values(True) + ".Nodup :=",
        "  _root_.W08SevenOrder.five_nodup_of_no_candidate r hcoord a b c d e hab hbc hcd hde hne", "",
        "theorem exists_five_nodup_explicit (r : _root_.Nat → ℝ)",
        "    (hcoord : " + coord(True, "    ") + ")",
        "    (hcross : " + crossing(True, "    ") + ") :",
        "    ∃ a b c d e : Fin 7, a < b ∧ b < c ∧ c < d ∧ d < e ∧",
        "      " + ten_values(True) + ".Nodup :=",
        "  _root_.W08SevenOrder.exists_five_nodup r hcoord hcross", "",
        "end W08SevenOrderGuards", "",
        "#print axioms _root_.W08SevenOrder.not_all_candidate_choices",
        "#print axioms _root_.W08SevenOrder.five_nodup_of_no_candidate",
        "#print axioms _root_.W08SevenOrder.exists_five_nodup",
        "#print axioms _root_.W08SevenOrderGuards.not_all_candidate_choices_explicit",
        "#print axioms _root_.W08SevenOrderGuards.five_nodup_of_no_candidate_explicit",
        "#print axioms _root_.W08SevenOrderGuards.exists_five_nodup_explicit", "",
    ])
    return "\n".join(lines), used_base, used_names


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--write", action="store_true", help="write deterministic Lean source")
    action.add_argument("--check", action="store_true", help="check existing Lean source bytes")
    args = parser.parse_args()
    raw = CERTIFICATE.read_bytes()
    assert sha256(raw).hexdigest() == CERTIFICATE_SHA256, "certificate digest mismatch"
    certificate = json.loads(raw)
    assert isinstance(certificate, dict)
    assert all(isinstance(k, str) and isinstance(v, str) for k, v in certificate.items())
    cycles, branches = replay(certificate)
    source, used_base, used_names = generate(certificate, cycles, branches)
    encoded = source.encode("utf-8")
    if args.write:
        SOURCE.write_bytes(encoded)
    else:
        assert SOURCE.read_bytes() == encoded, "generated source differs"
    print(json.dumps({
        "certificate_sha256": CERTIFICATE_SHA256,
        "source_sha256": sha256(encoded).hexdigest(),
        "source_bytes": len(encoded),
        "internal_nodes": len(certificate),
        "strict_cycle_leaves": len(cycles),
        "maximum_tests": max(map(len, cycles)),
        "cycle_lengths": dict(sorted(Counter(map(len, cycles.values())).items())),
        "coordinate_edges_available": len(BASE),
        "coordinate_edges_used": len(used_base),
        "switch_consequences_used": sum(n.startswith("h_s_") for n in used_names),
        "expanded_guards": 3,
        "axiom_reports": 6,
        "lean_compilation_claimed": False,
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
