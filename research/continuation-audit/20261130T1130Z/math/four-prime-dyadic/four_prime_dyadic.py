#!/usr/bin/env python3
"""Exact compact author certificate for all 2-powers over {3,5,7,r}.

This is an ordinary proof certificate, not a Lean or catalogue submission.
Parent files are immutable. Large coefficient arrays are kept only in memory.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import gcd, isqrt, prod
from pathlib import Path
import argparse
import importlib.util
import json
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
PARSER = argparse.ArgumentParser()
PARSER.add_argument("--emit", action="store_true")
PARSER.add_argument("--frozen-root", type=Path, default=HERE.parent,
                    help="Directory containing the frozen three-prime, dyadic-extension, and four-prime-probe packets")
ARGS = PARSER.parse_args() if __name__ == "__main__" else PARSER.parse_args([])
BASE = ARGS.frozen_root.resolve()
DEPENDENCIES = {
    "three_prime_positivity.py": "a93ea43e9ae0a5c5c1bf943d6e5985e38bd500880ecff4973a6863826a4d8ba3",
    "THREE_PRIME_POSITIVITY.md": "46eebad62a5a46ab65f42c59bb32692f10a76030e4399d61ff9fb9d26d080e6c",
    "THREE_PRIME_CERTIFICATE.json": "573cc512413db93da7d3748226d87b5912bf22f28206ef239e2797d3508d8be6",
    "dyadic-extension/DYADIC_EXTENSION.md": "2710dcaf70ea9efde143f1f079959237ddf40eeea8f560632891b03fbc89a920",
    "dyadic-extension/DYADIC_CERTIFICATE.json": "83d522de542c33278123528845b0673a72d726584da6550dc2211c628abd62d0",
    "dyadic-extension/INDEPENDENT_REVIEW.json": "edea43379eec9c8866be11e395cda6d0d6e0314456d613e91df59fb540387f59",
    "four-prime-probe/probe_four_prime.py": "907913dd50776e046da048761f5f64e6ece651286e386be9f44c49c36e7fdd65",
    "four-prime-probe/FOUR_PRIME_FAMILY.md": "cf2f0aa06e84d2764ae03644cc63becd98128aea90cedd98e49d77fe316bd378",
    "four-prime-probe/FOUR_PRIME_CERTIFICATE.json": "cd53e75c0b129a2272be096829d6a963b78281fb67935fae42ceaa199c6979d2",
    "four-prime-probe/INDEPENDENT_REVIEW.json": "41a42dfd161c8a38c31b16b393d6365f348e46106d4ac0ec9911d953d95d8716",
}
for name, expected in DEPENDENCIES.items():
    assert sha256((BASE/name).read_bytes()).hexdigest() == expected, name
spec = importlib.util.spec_from_file_location("frozen_four_prime", BASE/"four-prime-probe/probe_four_prime.py")
parent = importlib.util.module_from_spec(spec)
spec.loader.exec_module(parent)
previous_four = json.loads((BASE/"four-prime-probe/FOUR_PRIME_CERTIFICATE.json").read_text())
previous_dyadic = json.loads((BASE/"dyadic-extension/DYADIC_CERTIFICATE.json").read_text())
FROZEN_CORE_HASHES = {}
for row in previous_four["cases"]:
    for item in row["core_arrays"]:
        key = item["modulus"]
        assert key not in FROZEN_CORE_HASHES or FROZEN_CORE_HASHES[key] == item["arrays_sha256"]
        FROZEN_CORE_HASHES[key] = item["arrays_sha256"]

CORE_RECORDS = {}
DELTA = Q(29, 327040)
ODD_LOWER = Q(29, 163520)
ODD_UPPER = Q(731, 480)
ADDED_PRIME_BUDGET = Q(131, 48)


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


@lru_cache(None)
def core(primes):
    # The frozen builder compares literal Euler factors with the independent
    # prime-extension quotient construction through degree 2D.
    data = parent.core(primes, primes[-1])
    payload = json.dumps({"cyclotomic_coefficients": data["c"],
                          "inverse_period": data["inverse_period"]},
                         separators=(",", ":"), sort_keys=True).encode()
    digest = sha256(payload).hexdigest()
    assert digest == FROZEN_CORE_HASHES[data["modulus"]]
    CORE_RECORDS[data["modulus"]] = {
        "modulus": data["modulus"], "primes": list(primes), "degree": data["degree"],
        "arrays_sha256": digest, "dual_comparison_endpoint": 2*data["modulus"],
        "inverse_period": data["modulus"],
    }
    return data


def twice_h(data, n):
    polynomial = data["c"]
    return (polynomial[n] if n < len(polynomial) else 0) + data["inverse_period"][n % data["modulus"]]


def kernel_numerator(data, t, k):
    """2^(t+2) times D_t(h_D)(k)."""
    return (3*(1 << t)*twice_h(data, (1 << t)*k)
            + sum((1 << ell)*twice_h(data, (1 << ell)*k) for ell in range(1, t))
            - twice_h(data, k))


@lru_cache(None)
def class_data(primes):
    """All t=1..11 minima, witnesses, counts for one squarefree support."""
    data = core(primes)
    minima = [dict() for _ in range(12)]
    counts = Counter()
    for k in range(1, 3*data["modulus"]+1, 2):
        missing = tuple(p for p in primes if k % p)
        counts[missing] += 1
        last = twice_h(data, 2*k)
        numerator = 6*last-twice_h(data, k)
        for t in range(1, 12):
            if t > 1:
                following = twice_h(data, (1 << t)*k)
                numerator += (1 << t)*(3*following-last)
                last = following
            candidate = (numerator, k)
            if missing not in minima[t] or candidate < minima[t][missing]:
                minima[t][missing] = candidate
    assert len(counts) == 2**len(primes)
    for t in range(1, 12):
        for missing, (value, witness) in minima[t].items():
            assert value == kernel_numerator(data, t, witness)
    return minima, counts


def envelope(primes, t):
    bounds, rows = {}, []
    for mask in range(1, 1 << len(primes)):
        support = tuple(p for i, p in enumerate(primes) if mask >> i & 1)
        minima, counts = class_data(support)
        for missing, (numerator, witness) in minima[t].items():
            missing_mask = sum(1 << i for i, p in enumerate(primes) if p in missing)
            bounds[mask, missing_mask] = Q(numerator, 1 << (t+2))
            rows.append([mask, missing_mask, numerator, witness, counts[missing]])
    vertices = {}
    for states in product((0, 1, 2), repeat=len(primes)):
        value = Q(1)-Q(3, 1 << (t+2))
        for mask in range(1, 1 << len(primes)):
            ids = tuple(i for i in range(len(primes)) if mask >> i & 1)
            if any(states[i] == 0 for i in ids):
                continue
            missing_mask = sum(1 << i for i in ids if states[i] == 1)
            weight = prod(Q(1, primes[i] if states[i] == 1 else primes[i]-1) for i in ids)
            value += bounds[mask, missing_mask]*weight
        vertices[states] = value
    serialized = [[list(states), value.numerator, value.denominator] for states, value in vertices.items()]
    return vertices, {"primes": list(primes), "two_valuation": t,
                      "kernel_denominator": 1 << (t+2), "class_minima": sorted(rows),
                      "vertices": serialized, "raw_minimum": str(min(vertices.values()))}


def base_coprime_minimum():
    ps = (3, 5, 7)
    data = [core(tuple(p for i, p in enumerate(ps) if mask >> i & 1)) for mask in range(1, 8)]
    candidates = []
    for k in range(1, 316, 2):
        if gcd(k, 105) != 1:
            continue
        # The d=1 kernel is 3/4 at k=1 and 5/8 at odd k>1.
        numerator = 630 if k == 1 else 525
        numerator += sum((105//item["modulus"])*kernel_numerator(item, 1, k) for item in data)
        candidates.append((Q(numerator, 840), k))
    minimum, witness = min(candidates)
    assert (minimum, witness) == (Q(13, 60), 53)
    assert len(candidates) == 72
    return {"minimum": str(minimum), "witness_odd_k": witness,
            "window": [1, 315], "candidate_count": len(candidates)}


def repair_t1(r, vertices):
    ps = (3, 5, 7, r)
    outside = min(value for states, value in vertices.items() if states[:3] != (1, 1, 1))
    restricted = []
    for i, p in enumerate(ps[:3]):
        for last in (0, 1, 2):
            boundary = (1, 1, 1, last)
            interior = list(boundary)
            interior[i] = 2
            value = vertices[boundary]/p+(1-Q(1, p))*vertices[tuple(interior)]
            restricted.append({"restricted_prime": p, "fourth_state": last,
                               "boundary_value": str(vertices[boundary]),
                               "interior_value": str(vertices[tuple(interior)]),
                               "restricted_value": str(value)})
    # Retain the complete {3,5,7} block when those three valuations vanish.
    new_cores = []
    for mask in range(8):
        support = tuple(p for i, p in enumerate((3, 5, 7)) if mask >> i & 1)+(r,)
        new_cores.append(core(support))
    minima, counts = {}, Counter()
    for k in range(1, 3*105*r+1, 2):
        if gcd(k, 105) != 1:
            continue
        boundary = int(k % r != 0)
        numerator = sum((105//(item["modulus"]//r))*kernel_numerator(item, 1, k)
                        for item in new_cores)
        candidate = (numerator, k)
        if boundary not in minima or candidate < minima[boundary]:
            minima[boundary] = candidate
        counts[boundary] += 1
    assert counts == Counter({0: 72, 1: 72*(r-1)})
    JI, JB = (Q(minima[state][0], 840) for state in (0, 1))
    block_vertices = [Q(13, 60), Q(13, 60)+JI/(r-1), Q(13, 60)+JB/r]
    corrected = min(outside, *(Q(row["restricted_value"]) for row in restricted), *block_vertices)
    assert corrected >= DELTA
    return {
        "outside_BBB_line_minimum": str(outside), "restricted_endpoints": restricted,
        "correlated_block": {
            "formula": "J_r(k)=sum_{d|105} D_1(h_{dr})(k)/d",
            "restriction": "k>=1 odd and gcd(k,105)=1", "window": [1, 315*r],
            "integer_denominator": 840,
            "classes": [{"r_boundary": state, "numerator": minima[state][0],
                         "minimum": str(Q(minima[state][0], 840)), "witness_odd_k": minima[state][1],
                         "candidate_count": counts[state]} for state in (0, 1)],
            "three_mass_vertices": list(map(str, block_vertices)),
        },
        "corrected_lower_bound": str(corrected),
    }


def certificate():
    assert previous_four["large_r_lower_bound"] == str(ODD_LOWER)
    assert previous_four["generic_added_prime_budget"] == "131/[48(r-1)]"
    # A direct check of the finite-core height bounds used for the odd upper.
    ps = (3, 5, 7)
    upper = Q(1, 2)
    for mask in range(1, 8):
        support = tuple(p for i, p in enumerate(ps) if mask >> i & 1)
        data = core(support)
        height = {1: Q(1, 2), 2: Q(1), 3: Q(2)}[len(support)]
        assert all(abs(Q(twice_h(data, k), 2)) <= height for k in range(1, 2*data["modulus"]+1))
        upper += height*prod(Q(1, p-1) for p in support)
    assert upper == Q(5, 4)
    assert upper+ADDED_PRIME_BUDGET/10 == ODD_UPPER
    tail = (2-Q(1, 4096))*ODD_LOWER-ODD_UPPER/8192
    assert tail == Q(84769, 502333440) > DELTA
    assert DELTA == ODD_LOWER/2

    old_base = {row["two_valuation"]: row for row in previous_dyadic["finite_cases"] if row["primes"] == [3, 5, 7]}
    special = previous_dyadic["special_105_two_valuation1"]
    assert special["corrected_uniform_lower_bound"] == "3/20"
    base_rows, ranges, cases = [], [], []
    for t in range(1, 12):
        vertices, base_row = envelope(ps, t)
        if t <= 5:
            old_vertices = {tuple(v["states"]): Q(v["value"]) for v in old_base[t]["vertices"]}
            assert vertices == old_vertices
            assert base_row["raw_minimum"] == old_base[t]["raw_minimum"]
        beta = Q(3, 20) if t == 1 else min(vertices.values())
        assert beta > DELTA
        base_row["proved_lower_bound"] = str(beta)
        base_row["t1_repair_reused_from_frozen_parent"] = t == 1
        base_rows.append(base_row)
        alpha = 2-Q(1, 1 << (t+1))
        budget = alpha*ADDED_PRIME_BUDGET
        finite_r, threshold = [], 11
        while True:
            if prime(threshold):
                if beta-budget/(threshold-1) >= DELTA:
                    break
                finite_r.append(threshold)
            threshold += 1
        ranges.append({"two_valuation": t, "base_lower": str(beta),
                       "absolute_weight_sum": str(alpha), "large_r_threshold": threshold,
                       "large_r_lower_bound": str(beta-budget/(threshold-1)), "finite_r": finite_r})
        for r in finite_r:
            values, row = envelope((3, 5, 7, r), t)
            row["r"] = r
            if t == 1:
                row["repair"] = repair_t1(r, values)
                lower = Q(row["repair"]["corrected_lower_bound"])
            else:
                lower = min(values.values())
                assert lower >= DELTA
            row["proved_lower_bound"] = str(lower)
            cases.append(row)
    assert [row["large_r_threshold"] for row in ranges] == [37, 29, 29, 19, 19, 19, 19, 17, 17, 17, 17]
    assert len(cases) == 37
    t1_min = min(Q(row["proved_lower_bound"]) for row in cases if row["two_valuation"] == 1)
    other_min = min(Q(row["proved_lower_bound"]) for row in cases if row["two_valuation"] > 1)
    assert t1_min == Q(113, 76440) and other_min == Q(1, 20)
    coupled = base_coprime_minimum()
    assert len(CORE_RECORDS) == 63 and max(CORE_RECORDS) == 3255
    for name, expected in DEPENDENCIES.items():
        assert sha256((BASE/name).read_bytes()).hexdigest() == expected
    return {
        "schema": "a086811-four-prime-all-dyadic-v1",
        "status": "AUTHOR_EXACT_CERTIFICATE_PASS_NOT_LEAN",
        "theorem": "For every prime r>7, all a,b,c,d,e>=0, and every n>=2, s_{2^a*3^b*5^c*7^d*r^e}(n)>=29/327040.",
        "definition": "C_1=1-x; C_d=Phi_d for d>1; h_d(n)=[x^n](C_d+C_d^-1)/2; s_M(n)=sum_{d|M} h_d(n)/d.",
        "scope": "Fixed first three odd primes 3,5,7; arbitrary fourth prime and all exponents and degrees. Not arbitrary four-odd-prime supports or the unrestricted canonical cutoff sign.",
        "dependency_sha256": DEPENDENCIES,
        "coefficient_arrays_stored_in_certificate": False,
        "class_row_columns": ["support_mask", "boundary_mask", "minimum_kernel_numerator", "witness_odd_k", "candidate_count"],
        "class_window_rule": "1<=k<=3D, k odd, D=product of primes in support_mask; boundary bits mean p does not divide k",
        "vertex_row_columns": ["states", "numerator", "denominator"],
        "vertex_state_meanings": {"0": "absent mass", "1": "boundary mass 1/p", "2": "interior mass 1/(p-1)"},
        "uniform_lower_bound": str(DELTA),
        "odd_bounds": {"lower_for_n_at_least_2": str(ODD_LOWER), "upper_for_positive_n": str(ODD_UPPER),
                       "base_357_upper": str(upper), "added_prime_absolute_budget": "131/[48(r-1)]", "s_odd_M_at_1": "0"},
        "dyadic_tail": {"valuation_threshold": 12, "minimum_bound": str(tail)},
        "base_357_envelopes": base_rows, "base_105_coprime_kernel": coupled,
        "large_prime_ranges": ranges, "finite_four_prime_cases": cases,
        "core_records": [CORE_RECORDS[d] for d in sorted(CORE_RECORDS)],
        "aggregate_minima": {"t1_repaired_finite": str(t1_min), "t2_through_11_finite": str(other_min),
                             "large_prime_bounds": str(min(Q(row["large_r_lower_bound"]) for row in ranges))},
        "counts": {"finite_four_prime_cases": len(cases), "base_357_cases": len(base_rows),
                   "distinct_squarefree_cores": len(CORE_RECORDS), "largest_core": max(CORE_RECORDS),
                   "integer_coefficients_compared_by_two_constructions": sum(2*(2*d+1) for d in CORE_RECORDS),
                   "class_minima_in_case_records": sum(len(row["class_minima"]) for row in cases+base_rows),
                   "vertices_in_case_records": sum(len(row["vertices"]) for row in cases+base_rows),
                   "restricted_t1_endpoints": 63, "correlated_r_block_classes": 14,
                   "correlated_r_block_candidate_degrees": sum(sum(c["candidate_count"] for c in row["repair"]["correlated_block"]["classes"])
                                                              for row in cases if row["two_valuation"] == 1)},
        "all_finite_cases_meet_uniform_lower_bound": True,
    }


if __name__ == "__main__":
    result = certificate()
    data = json.dumps(result, sort_keys=True, separators=(",", ":"))+"\n"
    output = HERE/"FOUR_PRIME_DYADIC_CERTIFICATE.json"
    if ARGS.emit:
        output.write_text(data)
    else:
        assert output.read_text() == data
    print(json.dumps({"status": result["status"], "counts": result["counts"],
                      "aggregate_minima": result["aggregate_minima"],
                      "certificate_bytes": len(data.encode()), "certificate_sha256": sha256(data.encode()).hexdigest()}))
