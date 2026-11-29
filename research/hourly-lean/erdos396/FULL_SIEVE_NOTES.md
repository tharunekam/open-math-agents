# Erdős 396: complete bounded search of relaxed alignment progression

Date: 2026-11-29 UTC. Research only, no desk claim and no submission.

Target: Erdos396.erdos_396.R1.H2.R1.H3, next window k=18 (19 terms).
The preceding k=17 witness exists upstream. R4.H1 is already proved;
R4.H2 proof file was not found. R4 is the strict Mersenne-alignment
reduction, not the relaxed progression examined here. This search does not
establish R4.H2 or disprove the original existential conjecture.

## Result
For every integer t in [1,100001], n = 59397021684000*t-1 fails
n.descFactorial 19 | n.centralBinom. Endpoints from 59397021683999
through 5939761565421683999, sampled at precisely the stated progression,
not a continuous interval. Of 100001 multipliers, 74823 meet the four
sufficient excluded-residue conditions from ALIGNMENT_NOTES.md; even those
are all excluded. The remaining 25178 were checked too, without assuming
that outside-alignment implies failure.

Every row has one prime witness p, v_p(product) > v_p(binomial).
Generator uses exact floor valuations (Legendre's formula) and SymPy
factorization, then verifier independently uses repeated division of
each of 19 terms and digit-by-digit Kummer carries, with deterministic
64-bit Miller-Rabin bases. All witness primes are below 2^64.
No independent agent review was available; the implementations are separate.
Not a Lean-checked result.

Reproduction (do not run Python with -O):
  python full_sieve.py 1 100001 certificates.csv
  python verify.py 1 100001 certificates.csv
Executed in contiguous chunks; concatenated CSV rechecked for no gaps.
Output:
  {'certified': 100001, 'p>19': 99982, 'prime_power_bound': 82477,
   'old_bound': 82477, 'p<=19': 19}
  deficits (need,have): (1,0)=99969; (2,1)=17; (4,3)=4; (4,2)=4;
  (3,2)=2; (3,1)=1; (5,3)=1; (4,1)=1; (5,4)=1; (2,0)=1.
Among selected failure witnesses, 82477 satisfy both the old and new
bound; none is counted as an extra exclusion from the strengthened bound.
The other 17524 are certified by the exact valuations.

SHA-256 (tested source and concatenated CSV):
  full_sieve.py 4e2babf3ad722862d7673b7102fa88a5e034159974731aa22e52c5ce5e9ce40c
  verify.py 300da7b6d13d45a7090ac14971e87ec463f19bd6b713e372f64a86373078fc79
  PrimePowerExclusion.lean 8d7392b8f127579b3628afdc65ef1f0be3dd428c995e651b1f7f4086ac84cc81
  certificates.csv 296f914986afaf2532dc07133308696c5be0f6ea4f2c5f27a1de8eec63ecd595

## Prime-power obstruction
Let k<n, 0<=j<=k, p prime, p>2k, e>=1 and p^e | n-j.
Write n=p^e q+j. Because 2j<p, the first e positions of the
base-p doubling of n have zero carries. If 2n<p^(2e), all
carry positions at or above 2e are zero as well. Only e-1 possible
positions remain, so Kummer gives v_p(C(2n,n))<e, whereas the block
product contains p^e. Hence every solution satisfies p^(2e)<=2n.
Equivalently, if p is odd, the upper digit block q needs at least e
carries, so 2q>=p^e+1 and 2(n-j)>=p^e(p^e+1).
This generalizes the public forum's e=1 large-prime obstruction;
e.g. n=p^2, j=0, p>2k is excluded by the e=2 bound while the old
p^2>2n bound does not exclude it. No novelty claim. The Lean draft
formalizes only the first inequality via Nat.factorization_choose'
and a Finset cardinality bound, not the stronger odd-p form.
It remains uncompiled and may have elaboration errors.

## Source audit
- https://www.erdosproblems.com/forum/thread/396 (March 16 2026
  discussion on Kummer and e=1 large-prime obstruction).
- https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/396.lean
  exact statement. Natural endpoints with positive product necessarily
  have n>k because centralBinom is nonzero.
- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos396.erdos_396.R1.H2.R1.H3.R4.lean
  inspected source blob dc5d6dd8b3463f8d5600dea352d6ee35bd440c63.
- https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Nat/Choose/Factorization.lean
  exact factorization_choose', factorization_factorial, pow_factorization_choose_le.
- https://miller-rabin.appspot.com/ and
  https://docs.sympy.org/latest/modules/ntheory.html for 64-bit primality tests.

Protocol currently redirects claims to the event problems through 17:00
UTC on Nov 29. Live brief for R4/H3 not retrievable; do not claim without
desk access. Local Lean, Lake, Elan and gh absent; shell DNS failures for
github.com and lefttosolve.com. Official check not run. Do not submit
uncompiled helper. Rotate to an easier eligible known-result formalization
once event ends and verification works; further linear scanning of this
progression is low priority unless a new mathematical construction is found.
