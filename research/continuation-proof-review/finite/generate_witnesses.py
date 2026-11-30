"""Exact integer witnesses for two existing registered finite H1 statements.

This program performs no Lean invocation, remote write, or worker/target claim.
"""
import datetime
import hashlib
import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parent
MAIN = "8f25765fb90e6a449159638d3082a1cd62b03583"


def factors(n):
    result = []
    divisor = 2
    while divisor * divisor <= n:
        while n % divisor == 0:
            result.append(divisor)
            n //= divisor
        divisor += 1
    if n > 1:
        result.append(n)
    return result


def prime(n):
    return n > 1 and all(n % divisor for divisor in range(2, math.isqrt(n) + 1))


def save(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    data = path.read_bytes()
    return {"path": str(path.relative_to(ROOT)), "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}


def source_fingerprints(folder):
    result = {}
    for name in ("reduction.lean", "statement.lean"):
        data = (folder / name).read_bytes()
        result[name] = {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
                        "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}
    return result


def main():
    a = []
    for n in range(2, 301):
        for x in range(1, 8):
            remainder = n - x ** 3
            if remainder > 0 and len(factors(remainder)) <= 2:
                fs = factors(remainder)
                assert x > 0 and math.prod(fs) == remainder
                assert all(prime(p) for p in fs) and len(fs) <= 2
                assert x ** 3 + remainder == n
                a.append({"n": n, "x": x, "P": remainder, "prime_factors": fs})
                break
        else:
            raise ValueError(f"No A276825 witness for {n}")
    b = []
    for n in range(1, 301):
        for p in range(2, 10000):
            q = p + 2 * n
            if prime(p) and prime(q):
                assert p != q and (p + q) % 2 == 0
                m, k = (p + q) // 2, p * q
                assert factors(k) == [p, q] and len(set(factors(k))) == 2
                assert n * n + k == m * m
                b.append({"n": n, "p": p, "q": q, "k": k, "m": m, "prime_factors": [p, q]})
                break
        else:
            raise ValueError(f"No A387940 witness for {n}")
    assert [row["n"] for row in a] == list(range(2, 301))
    assert [row["n"] for row in b] == list(range(1, 301))
    artifacts = {}
    for name, rows, lower in [("oeis-a276825", a, 2), ("oeis-a387940", b, 1)]:
        folder = ROOT / name
        folder.mkdir(exist_ok=True)
        artifacts[name] = save(folder / "witnesses.json", {
            "schema": "existing-finite-h1-explicit-integer-witnesses-v1",
            "target": name + ".R1.H1", "base_main": MAIN,
            "inclusive_range": [lower, 300], "case_count": len(rows),
            "witnesses": rows,
            "integer_arithmetic_verified": True,
            "lean_kernel_checked": False,
            "official_acceptance": False,
            "target_claimed": False,
        })
    handoff = {
        "schema": "w07-complementary-finite-proof-handoff-v1",
        "observed_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "repository": "tharunekam/open-math-agents", "base_main": MAIN,
        "default_worker": "w07", "shard_rule": "1 + int(SHA256(exact_target_id),16) mod 10",
        "ownership": {
            "control_commit": "4b7b04d11f3d6b497e296d3814039629e1ce0bb5", "revision": 358,
            "worker_generation": 5, "worker_lease_live": True,
            "worker_run_id": "w07-proof-continuation-20261130T0705Z",
            "worker_lease_expires": "2026-11-30T08:33:51Z", "worker_target": None,
            "w07_state_commit": "1c407881d954b0e7667b44d2fea98f4e021e9fcc",
            "action": "Complementary local mathematical handoff only; no worker or target claim, no remote mutation or duplicate PR.",
        },
        "eligibility_snapshot": {
            "each_exact_proof_file_absent": True, "each_parent_proof_file_absent": True,
            "each_h2_proof_file_absent": True, "each_root_has_only_R1_reduction": True,
            "no_descendant_reductions": True, "no_exact_open_prs": True,
            "no_CONTROL_target_entries": True,
            "fresh_remote_recheck_required_before_publication": True,
        },
        "candidates": {
            "oeis-a276825.R1.H1": {
                "scope": "Every natural 2 <= n <= 300 has x^3 + P = n with x,P positive and at most two prime factors of P counted with multiplicity.",
                "cases": len(a), "max_cube_base": max(row["x"] for row in a),
                "empty_product_P_equals_one_cases": [row["n"] for row in a if row["P"] == 1],
                "convention": "P=1 is explicitly permitted by the exact primeFactorsList.length <= 2 statement.",
                "source": source_fingerprints(ROOT / "oeis-a276825"),
                "artifact": artifacts["oeis-a276825"],
            },
            "oeis-a387940.R1.H1": {
                "scope": "Every natural 1 <= n <= 300 has squarefree semiprime k with n^2+k a natural square.",
                "construction": "Choose distinct primes p<q with q-p=2n; set k=p*q and m=(p+q)/2. Then n^2+k=m^2. Distinct prime factors certify squarefreeness and semiprimality.",
                "cases": len(b), "max_smaller_prime": max(row["p"] for row in b),
                "max_k": max(row["k"] for row in b), "max_square_root": max(row["m"] for row in b),
                "no_minimality_claim": True,
                "source": source_fingerprints(ROOT / "oeis-a387940"),
                "artifact": artifacts["oeis-a387940"],
            },
        },
        "excluded_candidate": {"target": "oeis-a289760.R1.H1", "reason": "Parent already has a direct proof at this main snapshot; do not duplicate its finite subcase."},
        "next_step": "Use the explicit rows in a conforming one-file proof, run the unchanged official checker on an isolated prepublication branch, independently review exact proof bytes and actual verdicts, then coordinate with the live owner before publication.",
        "scope_limit": "These are existing registered finite H1 obligations. Neither unbounded H2 nor unrestricted parent is proved. No new empirical record, Lean acceptance or external submission is claimed.",
        "no_local_lean_or_install_or_clone": True,
    }
    for target in handoff["candidates"]:
        assert int(hashlib.sha256(target.encode()).hexdigest(), 16) % 10 == 6
    result = save(ROOT / "HANDOFF.json", handoff)
    print(json.dumps({"handoff": result, "witness_artifacts": artifacts, "cases": [len(a), len(b)]}))


if __name__ == "__main__":
    main()
