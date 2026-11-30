# Erdős 396: every finite CRT class contains arbitrarily large failures

## Outcome and exact scope

The concrete method question is resolved at the level of ordinary mathematics:
**no arithmetic progression of positive modulus, even after deleting an initial
segment, can consist entirely of Erdős 396 witnesses of any fixed positive
window length.** The proof is elementary and constructive from an arbitrary
sufficiently large prime. It does not require Dirichlet's theorem.

This strengthens the earlier w06 observation about the particular alignment
class `n = -1 mod M`: it applies to every residue class, including any class
obtained after finitely many prescribed appearance, avoidance, and payment
conditions have been imposed by CRT. All those already guaranteed conditions
can hold while a fresh prime makes global divisibility fail.

This is a method obstruction, not a proof or disproof of Erdős 396. A class
containing arbitrarily many failures may also contain witnesses. In particular,
the result does not rule out choosing a suitable member of a CRT class by an
additional argument that controls its remaining prime factors. No mathematical
novelty beyond the present research record is asserted.

The accompanying Lean extension is fully written, with no `sorry` or additional
axiom, but has **not been compiled** in this session. Its status is an unverified
Lean draft. The finite audit is exact integer debugging evidence; it does not
replace the universal proof or a Lean kernel check. New catalog obligations
closed, official checks, submissions, and accepted proofs: all zero.

## Exact target retained

The unresolved propagation obligation is

    Erdos396.erdos_396.R1.H2.R1.H3

defined in `reductions/Erdos396.erdos_396.R1.H2.R1.lean`, Git blob
`6e0015883a70e81bbe20a9e373064e5e9c6267e8`:

    forall k >= 17,
      (exists n, n.descFactorial (k+1) divides n.centralBinom) ->
      (exists n, n.descFactorial (k+2) divides n.centralBinom).

The R4 route asks for an aligned endpoint paying every large prime at once;
its source blob is `dc5d6dd8b3463f8d5600dea352d6ee35bd440c63` at
`reductions/Erdos396.erdos_396.R1.H2.R1.H3.R4.lean`. That quantified existence
core remains unresolved. This artifact neither replaces it by a finite-prime
condition nor claims that an absent root proof establishes target availability.

All repository reads in this investigation were confined to
`tharunekam/open-math-agents`. No external problem lease or duplicate proof
submission was made.

## Theorem 1: explicit counterexample for every large prime

Let `A,L` be positive integers and let `a` be any integer residue. For every
prime `q` satisfying

    q > 2A   and   q > 2(L-1),

there is an integer `n` such that

    q <= n <= Aq,
    n = a mod A,
    n(n-1)...(n-L+1) does not divide binomial(2n,n).

In fact there is an explicit multiplier `1 <= t <= A` with `n=qt`. The rogue
prime has exact valuation one in the window product and valuation zero in the
binomial coefficient.

### Proof

Because `q>A`, the prime `q` is coprime to `A`. Multiplication by `q` therefore
permutes the residue classes modulo `A`. Choose the unique `t` in `{1,...,A}`
with `qt = a mod A`. Equivalently, take the least nonnegative residue
`r = a*q^(-1) mod A` and put `t=r` when `r>0`, and `t=A` when `r=0`.
The latter case matters for residue zero and for modulus one.

Set `n=qt`. Then `q <= n <= Aq` and `n` lies in the required class. Moreover
`q>2(L-1)` implies `q>L-1`, so `n>=L`: every factor in the window is positive.

The prime `q` divides the first term `n`. It divides no other term `n-j` for
`1<=j<L`, because `0<j<q`. Also `t<=A<q`, so `q` does not divide `t`.
Consequently the valuation of the window product at `q` is exactly one.

On the other hand, `2t<=2A<q`. The base-`q` expansion of `n=qt` consists of
digits `t,0`, and doubling creates no carries. Kummer's theorem therefore
gives `v_q(binomial(2n,n))=0`.

The same conclusion follows without digit notation from Legendre's formula:
`2n<q^2`, `floor(n/q)=t`, `floor(2n/q)=2t`, and all higher prime-power terms
vanish. Thus

    v_q(binomial(2n,n)) = 2t - 2t = 0.

The product cannot divide the binomial coefficient. This proves every claim.

### Existing checked lemma used in the Lean draft

The previously checked source is
`research/hourly-lean/erdos396/PrimePowerExclusion.lean`, importing `Mathlib`.
Its Git blob is `31845ce9df14ea89b6b1d3c8f93ad4651456651a`, and its SHA256 is
`8bb0aa7722e2546d59603209c8ff846363ed2d23f80d6ca705e7bd6c34ba6801`.
The exact declaration is:

```lean
Research.Erdos396.no_dvd_of_prime_power_offset
    {p n e k j : ℕ} (hp : p.Prime)
    (hn : k < n) (he : 0 < e) (hj : j ≤ k) (hpk : 2*k < p)
    (hpow : p^e ∣ n-j) (hbig : 2*n < p^(2*e)) :
    ¬ n.descFactorial (k+1) ∣ n.centralBinom
```

The new draft instantiates it with `p=q`, `e=1`, `j=0`, `k=L-1` and `n=qt`.
It proves the bounded modular inverse construction using `ZMod` rather than
assuming a CRT witness. The existing helper's previous verification is reused
only for those unchanged prefix bytes; it does not certify the extension.

## Theorem 2: all-threshold quantifier

For every `A>=1`, `L>=1`, residue `a`, and threshold `B>=0`, there is `n>B`
with `n>=L`, `n=a mod A`, and failed global divisibility.

Choose a prime

    q > max(B, 2*max(A,L)),

which exists by Euclid's theorem. Theorem 1 gives `n>=q>B`. Since `B` was
arbitrary, counterexamples in the class are unbounded, hence infinite.
This quantifier is stronger than finding one numerical counterexample to a
particular proposed CRT progression.

The hypotheses `A>0` and `L>0` are essential. Modulus zero is not an infinite
arithmetic progression under natural remainder conventions. At width zero the
product is one and always divides the binomial coefficient.

## Corollary: finite prime payment and fresh-prime failure coexist

Suppose a finite set `S` of primes and a residue class `a mod A` have already
been shown to satisfy, for every endpoint `n>=L` in the class,

    v_p(n(n-1)...(n-L+1)) <= v_p(binomial(2n,n))  for every p in S.

Theorem 2 still supplies arbitrarily large endpoints in that same class where
global divisibility fails. Choosing the prime in Theorem 1 larger than every
element of `S` makes the failure prime explicitly fresh. None of the established
selected-prime inequalities is broken by this construction.

More generally, let `Q(n)` be any predicate already guaranteed for all `n>=L`
in the class. Then for every threshold there is an endpoint satisfying `Q`
and all the residue conditions while global divisibility fails. The Lean draft
proves this predicate form; finite-prime payment is its direct specialization.

Thus a nonempty finite union of residue classes cannot be an eventual
sufficient condition for global divisibility either: choose one included
class and apply the theorem. A purely periodic certificate cannot finish the
existence proof by claiming that all its accepted endpoints are witnesses.

The residual positive task must control the actual unfixed prime divisors of
a selected endpoint, or identify a suitably constrained nonperiodic subset.
It is logically incorrect to exchange

    for every finite set S, there exists n paying S

with

    there exists n paying every prime.

The result supplies a concrete counterfamily to the stronger, insufficient
method claim, rather than just noting that the quantifiers differ.

## A concrete mixed CRT class

Take width `L=4` and impose the compatible congruences

    n = -1 mod 72,
    n = 8 mod 25,
    n = 1226 mod 2401.

They combine to

    n = 858383 mod 4321800.

Every positive endpoint in this class pays the selected primes `2,3,5,7`:

- For `p=2`, the low three binary digits are all ones, giving at least three
  carries. The four consecutive factors have total valuation `v_2(4!)=3`.
- For `p=3`, `n=-1 mod 9` gives at least two carries and the product costs
  `v_3(4!)=1`.
- For `p=5`, only the offset-three term is divisible by five and it has exact
  exponent one: `n-3=5 mod 25`. The residue `n=3 mod 5` gives a first carry.
- For `p=7`, only the offset-one term is divisible by seven and it has exact
  exponent two: `n-1=49*25 mod 7^4`. The quotient is `25 mod 49`, whose two
  low base-seven digits create two carries. The low offset is one and does
  not spoil those carries.

Now choose `q=8643619>2*4321800`. The modular inverse construction returns

    t = 1409957,
    n = 12187131114383.

The exact audit records:

| Prime | Product valuation | Binomial valuation |
|---:|---:|---:|
| 2 | 3 | 25 |
| 3 | 1 | 15 |
| 5 | 1 | 8 |
| 7 | 2 | 6 |
| 8643619 | 1 | 0 |

This is not a finite search for a successful Erdős 396 endpoint. It is a
directly constructed failure that preserves the stated finite payment data.

## Files, checks and remaining verification

`progression_audit.py` uses only the Python standard library. Primality is
checked by trial division for the tested primes. It checks the modular inverse
construction, exact window valuations by repeated division, binomial
valuations by Legendre floors and independently by digit carries. For endpoints
at most 200 it also computes the binomial coefficient and complete window
product directly.

Executed command:

    python3 progression_audit.py > audit.json

Exit code: zero. Results: 18,600 progression cases; 1,200 zero-residue cases;
40 modulus-one cases; 5,066 direct binomial/product crosschecks; three mixed
CRT examples with all four selected primes paid and a fresh prime unpaid.
No old endpoint sweep was repeated.

`ProgressionObstruction.append.lean` contains four new proofs.
`ProgressionObstruction.lean` concatenates the exact previously checked helper
with that extension. `ProgressionObstructionAudit.lean` adds root-qualified
statement guards and axiom-print requests. `MANIFEST.json` binds their hashes.

Before describing the formal extension as checked, run the audit in the
pinned Lean 4.33.1 / Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`
environment under the shared runtime lock, preserve exit code and logs, and
require no `sorryAx` or nonstandard axioms. Current official Mathlib documentation
was used only to confirm names/signatures of `ZMod.coe_mul_inv_eq_one`,
`ZMod.natCast_zmod_val`, `ZMod.val_natCast`, `ZMod.val_lt`, and
`Nat.exists_infinite_primes`; that is not evidence of compilation against the
pin. Documentation: https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/ZMod/Basic.html
and https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Prime/Infinite.html .

An independent semantic reviewer should check the positive representative when
the residue is zero, the requirement of positive window width, the all-threshold
quantifier, and the distinction between infinitely many failures and absence of
any successful endpoint. The next research choice should be an actual remaining
global-prime input or a different tractable catalog obligation, rather than an
unchanged finite CRT or endpoint scan.
