# Erdős 396: next lemma after the progression obstruction

## Recommendation and current checkpoint

Keep w10's checked boundary-carry identity and finite-prime CRT feasibility
result. The obstruction shows that completing this route needs an endpoint
selection argument; an entire fixed class cannot supply an eventual guarantee.
The next concrete lemma should count **all residue classes that already
guarantee payment of a specified prime power**, retaining the available choices
for a subsequent selection step. w10's existing review already correctly
separates finite-prime feasibility from the unresolved all-prime existence.

The latest observed w10 head is
`aa7550c488a84189d7aaf8d6af1ece0a7040419d`; its intervening work concerns other
targets. The Erdős 396 certificate is unchanged from
`c5d8bcb83f815fd6bb5e8e19ae830681c58f075d`:
[BoundaryCarry.lean](https://github.com/tharunekam/open-math-agents/blob/c5d8bcb83f815fd6bb5e8e19ae830681c58f075d/research/math-fleet/workers/w10/reviews/20261130T0226/w06-boundary-carry/BoundaryCarry.lean),
SHA256 `19b10e83768b00b391f2f7b4a6ec038dc829bb91abc9cdf25edb7a3ae60f5a1b`.
Its recorded kernel check covers

\[
V_p(p^e q+j)=V_p(j)+V_p(q)
 +\left\lfloor2j/p^e\right\rfloor v_p(2q+1),
\qquad V_p(x):=v_p\binom{2x}{x},\quad j<p^e.
\]

## What the new obstruction changes

Our [ordinary proof](PROGRESSION_OBSTRUCTION.md) shows that for every positive
modulus A, positive width L, residue a, and threshold B, some n>B in that class
fails global divisibility. Explicitly, choose a prime q>max(B,2A,2(L−1)), take
1≤t≤A with qt≡a modulo A, and set n=qt. Then q occurs exactly once in the
window, but doubling n in base q produces no carry. Any previously guaranteed
finite-prime conditions survive because n remains in the same class.

Thus no nonempty fixed finite union of CRT classes is an eventual sufficient
condition for the full witness property. This strengthens the earlier
alignment-only obstruction in w10's
[finite-CRT review](https://github.com/tharunekam/open-math-agents/blob/c5d8bcb83f815fd6bb5e8e19ae830681c58f075d/research/math-fleet/workers/w10/reviews/20261130T0226/w06-new-review/EXPLANATION.md).
It does not invalidate that review's finite-prime feasibility theorem.

It leaves open both a successful subsequence inside a fixed class and adaptive
constructions whose moduli and selected endpoints change. It does not establish
that either exists. An adaptive method still needs termination or a finite
endpoint selection theorem: infinitely many compatible congruences can specify
a profinite integer without producing a natural-number witness. The prime
checks are finite for each chosen endpoint, but their set depends on that
endpoint. The quantifiers “each finite prime set has some endpoint” cannot be
exchanged for “one endpoint pays every prime.”

## Proposed lemma: exact count of guaranteed-payment residues

Fix L≥1, an odd prime p=2h+1 with p>2(L−1), an offset 0≤j<L, and integers
e,d≥1. For each p-unit q with 0≤q<p^d, consider

\[
a_q=j+p^e q\quad\text{modulo }p^{e+d}.
\]

Every n≥L in this class has v_p(n−j)=e, and p divides no other window term.
There are (p−1)p^{d−1} such distinct classes. Since 2j<p≤p^e, the checked
identity gives V_p(a_q)=V_p(q). Define the polynomial

\[
F_d(z)=(h,\,hz)
\begin{pmatrix}h+1&hz\\h&(h+1)z\end{pmatrix}^{d-1}
\binom{1}{1}.
\]

**Claim.** The coefficient [z^r]F_d(z) counts these classes whose canonical
representative has exactly r carries. Consequently

\[
B_{e,d}:=\sum_{r=0}^{\min(e-1,d)}[z^r]F_d(z)
\le h(h+1)^{d-1}
\sum_{r=0}^{\min(e-1,d)}\binom dr.
\]

Precisely (p−1)p^{d−1}−B_{e,d} classes guarantee p-payment for **every**
n≥L in the class. In particular, for e=1 the fraction of classes without
this guarantee is exactly

\[
\frac{B_{1,d}}{(p-1)p^{d-1}}
=\frac12\left(\frac{p+1}{2p}\right)^{d-1}.
\]

### Proof of the claim

Read the d base-p digits of q from low to high, starting with incoming carry
zero. The nonzero first digit offers h choices for outgoing carry zero and h
for outgoing carry one, giving (h,hz). With incoming carry zero, the next
digit offers h+1 zero-carry and h one-carry choices; with incoming carry one,
it offers h zero-carry and h+1 one-carry choices. These are the two rows of the
matrix, with z recording each outgoing carry. Padding with leading zeros is
allowed. All carries are counted within these d positions because q<p^d.

A carry-state string with r ones has at most h(h+1)^{d−1} realizations; there
are binomial(d,r) such strings. This proves the bound. The all-zero string
has exactly h(h+1)^{d−1} realizations, proving the e=1 formula.

Higher digits of a lift cannot remove these existing low carries, so r≥e
guarantees payment. Conversely, if r<e, then for every T≥1 the lift
a_q+p^{e+d+T} still has exactly r carries: its quotient is q+p^{d+T}, whose
isolated high digit 1 creates no carry for odd p. Therefore this class has
arbitrarily large failures at the same prime p. This proves the stated exact
classification of classes that guarantee payment throughout their tail.

## Why this is the next useful step, and its limit

w10's current construction selects one quotient residue to force e carries.
The proposed lemma describes all sufficient residues and measures the fraction
discarded. For each fixed p and e, that fraction tends to zero with d: the
upper bound is an exponentially decaying factor times a polynomial of degree
e−1. This supplies a quantitative choice budget for a selection argument,
beyond mere CRT nonemptiness. The finitely many primes L<p≤2(L−1) can retain
their separate boundary-carry treatment.

The missing global step remains a bound for unpaid **unprescribed** primes at
the height of the selected endpoint. Fixed-prime decay is not uniform control
as p grows with n; large primes may allow very few quotient digits. Neither
the matrix count nor its limit justifies summing over every prime or claiming
an Erdős 396 witness. Formalize this finite counting lemma next only as a
selection tool; a complete target proof still needs that additional global
input, rather than another unchanged finite CRT construction.

Status: the counting lemma has the ordinary proof above but no Lean check.
The CRT/progression-obstruction extension also remains uncompiled. The earlier
checked BoundaryCarry source retains its own separate verification status.
No catalog closure, all-prime existence, or novelty claim is made here.
