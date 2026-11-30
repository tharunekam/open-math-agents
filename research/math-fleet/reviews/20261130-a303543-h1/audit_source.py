"""Read-only, independent arithmetic audit of the three selected GitHub snapshots."""
from collections import Counter
from hashlib import sha256, sha1
from pathlib import Path
from math import comb, isqrt
import json
import re
import sys


def identity(path):
    b = path.read_bytes()
    return {"sha256": sha256(b).hexdigest(),
            "git_blob_sha1": sha1(f"blob {len(b)}\0".encode()+b).hexdigest()}


def main():
    paths = [Path(f) for f in ("proof_snapshot.lean","reduction_snapshot.lean",
                               "statement_snapshot.lean")]
    if len(sys.argv)>1:
        checkout=Path(sys.argv[1])
        paths=[checkout/relative for relative in ("proofs/oeis-a303543.R1.H1.lean",
              "reductions/oeis-a303543.R1.lean","statements/oeis-a303543.lean")]
    source, reduction, root = [p.read_text() for p in paths]
    assert identity(paths[0])["sha256"] == 'd7ba19286c061a51e5ef22f2a5d39023e72de7ec9dd1810bfadb2e23435dead5'
    goal = ("∃ a b k m : ℕ, 0 < k ∧ 0 < m ∧ "
            "a ^ 2 + b ^ 2 + catalan k + catalan m = n")
    assert goal in root and reduction.count(goal)==2
    assert "∀ n : ℕ, n ≤ 300 →\n    (1 < n →\n    " + goal in reduction
    assert "∀ n : ℕ, 300 < n →\n    (1 < n →\n    " + goal in reduction
    prefix, firstpass = source.split("  interval_cases n\n")
    assert "theorem OMA.solution : OMA.R_oeis_a303543_R1.H1 := by\n  intro n hn\n" in prefix
    rows = firstpass.splitlines()
    assert len(rows)==301 and rows[:2]==['  · intro h; omega']*2
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|of_decide_eq_true)\b', source)
    cats=[1]
    for k in range(1,6):
        cats.append(sum(cats[i]*cats[k-1-i] for i in range(k)))
    assert cats==[comb(2*j,j)//(j+1) for j in range(6)]
    lemmas = {1:"catalan_one", 2:"catalan_two",3:"catalan_three",
              4:"a303543_catalan_4",5:"a303543_catalan_5"}
    witnesses=[]
    for n,row in enumerate(rows[2:],2):
        m=re.fullmatch(r"  · intro _; exact ⟨(\d+), (\d+), (\d+), (\d+), by norm_num \[([a-z0-9_, ]+)\]⟩",row)
        assert m, (n,row)
        a,b,k,j=map(int,m.groups()[:4])
        assert 0<k<=j<=5 and 0<=a<=b
        assert n==a*a+b*b+cats[k]+cats[j], n
        assert m.group(5).split(", ")==[lemmas[i] for i in dict.fromkeys([k,j])]
        witnesses.append([n,a,b,k,j])
    # Independent complete enumeration using two ordinary indicator tables.
    # The set of admissible unordered shifts is independent of the certificates.
    shifts = {cats[x]+cats[y] for x in range(1,6) for y in range(x,6)}
    sumsq = {a*a+b*b for a in range(18) for b in range(a,18)}
    attainable = {s+t for s in shifts for t in sumsq}
    assert set(range(2,301)) <= attainable
    obstruction_primes = [7,43,31,139,3,3,547,3,3,3,3,7,103,11,239]
    for shift,p in zip(sorted(shifts),obstruction_primes,strict=True):
        assert p%4==3 and all(p%i for i in range(2,isqrt(p)+1))
        assert (562-shift)%p==0 and (562-shift)%(p*p)!=0
    assert 562 == 5**2 + 20**2 + cats[3] + comb(12,6)//7
    result={"target":"oeis-a303543.R1.H1","source_commit":"bc6e24c9da95c40cd1653fab57a2726c878b015e",
            "file_identities":{role:identity(p) for role,p in zip(("proof","reduction","statement"),paths)},
            "vacuous_branches":[0,1],"witness_count":len(witnesses),
            "stronger_ordering_in_each_tuple":True,
            "Catalan_0_to_5":cats,
            "largest_square_base":max(w[2] for w in witnesses),
            "largest_used_catalan_index":max(w[4] for w in witnesses),
            "max_index_histogram":dict(sorted(Counter(w[4] for w in witnesses).items())),
            "edge_certificates":[witnesses[0],witnesses[-1]],
            "covered_by_independent_sumset":299,
            "bounded_shift_obstruction":{"n":562,"shifts":sorted(shifts),
            "prime_dividing_to_first_power":obstruction_primes}}
    print(json.dumps(result,indent=2))


if __name__=="__main__":
    main()
