#!/usr/bin/env python3
"""Independent source-only audit of the cached-convolution diagnostic candidate.

Does not invoke Lean, run the expensive search, or modify candidate inputs.
The finite source comparison is accompanied by a general arithmetic argument
in REVIEW.json; no random arithmetic sample is presented as a formal proof.
"""
from pathlib import Path
import hashlib
import json
import re

OUT = Path(__file__).resolve().parent
WORK = OUT.parents[1]
REPAIR = WORK / "green14_publication/repair"
INPUTS = {
    "generator": ("green14_publication/repair/cache_convolution.py", "19c4eceb3e87ba14dc3e275876caca05076a88d6d7d37588e24a369bcce42495"),
    "cut82_original": ("green14_repair/optimized-probe/Green15TimedSubtree.lean", "229b66c3166b56e5b767acf7245fe1a695badfc949843c4f01652243bf029402"),
    "terminal2044_original": ("green14_publication/terminal2044/terminal2044-result/terminal/original.lean", "431cf41d2a49c014d4b383deba3405da85449ea1a325657a3af89aca225928e6"),
    "cut82_candidate": ("green14_publication/repair/Green14CachedCut82.lean", "0bf3042c3e2d2eaa63227dd89f5b49c61c16393c3b38a953df437f8747cc0a39"),
    "terminal2044_candidate": ("green14_publication/repair/Green14CachedTerminal2044.lean", "fc44853be0b3805e55774069b79b1f1c2a8b14dc2d7bc025ba165d5d197fb54b"),
    "guarded_baseline": ("green14_publication/repair/Green14CacheBaseline.lean", "ff1796c3c4273fa48230e58eb1d1ba0039312c0cc7c958230279a79e4f107eeb"),
    "guarded_candidate": ("green14_publication/repair/Green14CacheCandidate.lean", "ae307385b47337acea927f9a03cee9f0576cbc2707ca4940edae6c57ca314fef"),
    "guard_suffix": ("green14_publication/repair/cache-guards.lean.txt", "8e4061c41f6ceb7b6536b08fa530030febf32a2ba329b9af771bd1e91856287a"),
    "probe_manifest": ("green14_publication/repair/cache-probe-manifest.json", "217c392de783446208da5ec04dea8f4062956d200eac80b2adb999391a7e0792"),
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def once(text, old, new):
    require(text.count(old) == 1, "unexpected occurrence count for " + old[:80])
    return text.replace(old, new)


def erase_cache_changes(text):
    """Reverse the specific reviewed changes, rejecting all unexpected bytes."""
    text = once(text, "  cachedCounts : Nat\n", "")
    kernel = re.findall(r"^private def kernel : Nat := 0x[0-9a-f]+\n\n", text, re.M)
    require(len(kernel) == 1, "kernel changed or duplicated")
    text = once(text, kernel[0], "")
    text = once(text, "private def choose (s : State)", kernel[0] + "private def choose (s : State)")
    text = once(text,
        "  {s with\n    candidates := s.candidates ^^^ (s.candidates &&& point p)\n"
        "    cachedCounts := if s.candidates &&& point p = 0 then s.cachedCounts\n"
        "      else s.cachedCounts - (kernel <<< (stride*p))}",
        "  {s with candidates := s.candidates ^^^ (s.candidates &&& point p)}")
    text = once(text,
        "  let nextCandidates := (s.candidates ^^^ (s.candidates &&& unavailable)) ||| q\n  ⟨nextCandidates,",
        "  ⟨(s.candidates ^^^ (s.candidates &&& unavailable)) ||| q,")
    text = once(text,
        "   (if p%2=1 then s.oddHalf ||| point (p/2) else s.oddHalf),\n   nextCandidates * kernel⟩",
        "   if p%2=1 then s.oddHalf ||| point (p/2) else s.oddHalf⟩")
    text = once(text, "⟨blankMask, 0, 0, 0, 0, 0, blankMask * kernel⟩", "⟨blankMask, 0, 0, 0, 0, 0⟩")
    text = once(text, "⟨blankMask, 0,0,0,0,0, blankMask * kernel⟩", "⟨blankMask, 0,0,0,0,0⟩")
    text = once(text, "  let counts := s.cachedCounts\n", "  let counts := s.candidates * kernel\n")
    require("cachedCounts" not in text, "unreviewed cached-field use")
    return text


def state_inventory(text):
    states = re.findall(r"^private def (\w+) : State := (.+)$", text, re.M)
    available = set()
    initial = "choose (choose (choose ⟨blankMask, 0, 0, 0, 0, 0, blankMask * kernel⟩ 108) 112) 217"
    transitions = 0
    aliases = 0
    for name, body in states:
        require(name not in available, "duplicate state")
        if name == "initial":
            require(body == initial, "changed initial state")
        elif match := re.fullmatch(r"(choose|erase) (\w+) (\d+)", body):
            require(match[2] in available, "state depends on an unavailable parent")
            transitions += 1
        else:
            require(body in available, "extra state constructor outside choose/erase/initial")
            aliases += 1
        available.add(name)
    require(text.count("⟨blankMask,") == 2, "additional blank-state constructor")
    require(len(re.findall(r"^\s*candidates :=", text, re.M)) == 1, "additional candidate mutation")
    return {"named_states": len(states), "choose_or_erase_transitions": transitions, "aliases": aliases, "initialized_roots": 1}


def main():
    data, fingerprints = {}, {}
    for key, (path, expected) in INPUTS.items():
        content = (WORK / path).read_bytes()
        require(sha(content) == expected, "source changed: " + path)
        data[key] = content
        fingerprints[key] = {"path": path, "bytes": len(content), "sha256": sha(content)}
    pair_results = {}
    for stem in ("cut82", "terminal2044"):
        old = data[stem + "_original"].decode()
        new = data[stem + "_candidate"].decode()
        require(erase_cache_changes(new) == old, "change outside the precisely reviewed cache rewrite")
        start, finish = "private def HasRed", "private def selectRows"
        require(old[old.index(start):old.index(finish)] == new[new.index(start):new.index(finish)], "logical invariant or soundness proof changed")
        require(old[old.index("private def fallback"):].replace("⟨blankMask, 0,0,0,0,0⟩", "⟨blankMask, 0,0,0,0,0, blankMask * kernel⟩") == new[new.index("private def fallback"):], "search, hints, closures, endpoints or targets changed")
        require(not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", new), "forbidden source construct")
        require(new.count("cachedCounts") == 5, "unexpected cache consumers")
        require(old.count("decide +kernel") == new.count("decide +kernel"), "kernel closure tactic changed")
        require(new.startswith("import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1\nimport Mathlib\n"), "canonical original import changed")
        pair_results[stem] = {"exact_inverse_diff_pass": True, "soundness_region_byte_identical": True, "tail_except_ignored_initial_cache_byte_identical": True, "kernel_decide_occurrences_unchanged": new.count("decide +kernel"), "state_inventory": state_inventory(new)}

    require(data["guarded_baseline"] == data["cut82_original"] + data["guard_suffix"], "baseline guard binding changed")
    require(data["guarded_candidate"] == data["cut82_candidate"] + data["guard_suffix"], "candidate guard binding changed")
    guard = data["guard_suffix"].decode()
    require("(evidence : _root_.OMA.W315Gap112.CutEvidence) :\n    _root_.OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1.H1 :=\n  _root_.OMA.green15_diagnostic evidence" in guard, "conditional target guard drops its premise")
    require("theorem cachedFiniteSubtree82Guard : Closed cutState82 := timedSubtree82" in guard, "cut82 guard assumes its closure")
    require(guard.count("#print axioms ") == 2, "wrong extra guard report count")
    cut_source = data["cut82_candidate"].decode()
    evidence_count = len(re.findall(r"^\s+\w+ : Closed cutState\d+$", cut_source, re.M))
    require(evidence_count == 215, "conditional endpoint evidence scope changed")
    require("private def timedSubtree82 : Closed cutState82 :=\n  check_sound 218 cutState82 3309 (by decide +kernel)" in cut_source, "cut82 computation replaced or changed")
    manifest = json.loads(data["probe_manifest"])
    require(len(manifest["expected_reports"]) == 4 and manifest["require_exactly_four_complete_distinct_reports"] is True, "wrong report gate")
    require(manifest["allowed_axioms"] == ["propext", "Classical.choice", "Quot.sound"] and manifest["reject_compiler_errors_or_sorryAx"] is True and manifest["require_exit_zero"] is True, "weakened diagnostic acceptance")
    require(manifest["full_target_proved"] is False and manifest["official_acceptance"] is False, "incorrect diagnostic scope")
    for name, key in [("Green14CacheBaseline", "guarded_baseline"), ("Green14CacheCandidate", "guarded_candidate")]:
        require(manifest["sources"][name] == {k: fingerprints[key][k] for k in ("bytes", "sha256")}, "manifest does not bind exact guarded bytes")

    report = {
        "schema": "green14-cached-convolution-independent-source-review-v1",
        "source_review": "PASS_FOR_BOUNDED_DIAGNOSTIC",
        "formal_compilation_claim": False,
        "performance_claim": False,
        "official_acceptance": False,
        "files": fingerprints,
        "generator_review": "Reviewed the hash-pinned local Python transformer. It uses explicit single-occurrence substitutions and reports its numerical examples as non-Lean evidence. This independent audit reverses the source changes itself and does not execute the author's random arithmetic check or use those examples as the general invariant proof.",
        "source_pairs": pair_results,
        "general_cache_invariant": {
            "statement": "cachedCounts = candidates * kernel",
            "initial": "The literal blank state initializes cachedCounts to blankMask * kernel; each initial choose recomputes from its exact nextCandidates.",
            "choose": "Both old candidate operations and new nextCandidates are identical; the new final field is exactly nextCandidates * kernel.",
            "erase_absent_bit": "For q = 2^(4*p), if C & q = 0, clearing the absent bit leaves C unchanged and preserves the old cache.",
            "erase_present_bit": "If C & q is nonzero, the one-bit mask makes C & q = q. Then C >= q and C xor q = C - q. Therefore C*K >= q*K, and Lean natural subtraction does not truncate unexpectedly: C*K - (K << (4*p)) = C*K - q*K = (C-q)*K.",
            "scope": "The argument holds for arbitrary natural candidates C, nonnegative kernel K and p, including empty masks and absent bits; no 4-bit-lane assumption is needed for this multiplication identity.",
            "reachable_states": "The inventory verifies every named state is the correctly initialized root, an alias, or an existing-parent choose/erase result. The cache invariant therefore holds by induction on these constructors and on search recursion.",
            "formalization_status": "Mathematical source argument; no new Lean invariant theorem or local compilation is claimed."
        },
        "soundness_independence": "Compatible and Closed do not constrain cachedCounts. They quantify over arbitrary State values. All raw action validation and soundness proofs are byte-identical. The cache influences row selection only; rawAction still checks positive bounded steps, endpoints, actual remaining bits and valid singleton/point facts. Thus a bad cache could change completion/performance but cannot provide an unproved mathematical fact to checkWith_sound.",
        "first_six_state_fields": "Projection to the old six fields commutes with choose and erase and agrees at the initial state. The changed state representation therefore preserves all Compatible witnesses used by the endpoint and cut arguments.",
        "cut82_scope": {"verified_if_probe_passes": "Closed cutState82, by check_sound 218 cutState82 3309", "full_endpoint": "CutEvidence -> exact registered gap-112 H1", "cut_evidence_fields": 215, "unconditional_full_H1": False},
        "terminal2044_scope": "Exactly the previous explicit conditional target: blue 74,77,80,83,86,89,92,95,53; red 98; then unchanged original gap-112 hypotheses and conclusion. No CutEvidence premise is introduced. Raw rewritten terminal is not yet compiled or accepted.",
        "bounded_probe": {"cut82_timeout_seconds": 300, "suggested_flags": manifest["suggested_lean_flags"], "four_required_reports": manifest["expected_reports"], "require_both_exact_guarded_source_hashes": True, "no_actual_run_reviewed_here": True},
        "remaining_risks": ["Lean elaboration of updated State constructors and simp proofs must succeed on the exact guarded bytes.", "The added large natural cache may retain more memory despite replacing multiplications on erase steps; only the bounded pilot can establish resource behavior.", "A successful cut82 pilot cannot establish compilation or resource use for terminal2044, and neither diagnostic constitutes unchanged official one-file acceptance."],
        "recommended_next_action": "Run the owner-authorized exact guarded cut82 comparison within 300 seconds; inspect complete actual axiom reports and resource evidence. Consider the 1800-second terminal2044 probe only after the pilot supports the resource change."
    }
    (OUT / "REVIEW.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"source_review": report["source_review"], "source_pairs": pair_results, "cut82_scope": report["cut82_scope"], "review_sha256": sha((OUT / "REVIEW.json").read_bytes())}, indent=2))


if __name__ == "__main__":
    main()
