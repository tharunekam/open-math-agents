# Universal boundary-carry valuation identity

## Exact theorem

For every prime `p` and natural numbers `e,q,j` with `j < p^e`, let

\[
V_p(x)=v_p\binom{2x}{x},\qquad P=p^e,\qquad c=\left\lfloor\frac{2j}{P}\right\rfloor.
\]

The public theorem `Research.Erdos396.BoundaryCarry.centralBinom_block_valuation`
states the full identity

\[
V_p(Pq+j)=V_p(j)+V_p(q)+c\,v_p(2q+1).
\]

All valuations are expressed by `Nat.factorization` in Lean. The final term is
the prime valuation of the positive integer `2*q+1`, not of its central
binomial coefficient. Division is natural-number division. The hypothesis
`j<P` implies `c≤1`.

There is no restriction `e>0`, `q>0`, `p≠2`, or `2j<P`. In particular, `e=0`
forces `j=0`; `q=0` gives a correction valuation of zero; and for `p=2` the odd
integer `2q+1` has valuation zero. The incoming-carry case `c=1` remains fully
represented for odd primes.

## Proof

Write `F_p(x)=v_p(x!)`. Mathlib already gives the one-digit factorial valuation
recurrence. Induction across the `e` digits of the low block yields

\[
F_p(Pq+j)=F_p(j)+F_p(q)+qF_p(P).
\]

This identity is proved directly for every allowed parameter. It is not inferred
from sampled values or from the older pointwise high-block carry equivalence.

Let `r=(2j)%P`. Then `2j=Pc+r` and
`2(Pq+j)=P(2q+c)+r`. Apply the factorial block identity to these expressions and
to `Pq+j`. The central-binomial factorial identity gives

\[
V_p(x)+2F_p(x)=F_p(2x).
\]

Finally, because `c` is zero or one,

\[
F_p(2q+c)=F_p(2q)+c\,v_p(2q+1),\qquad F_p(c)=0.
\]

Substitution and cancellation give the exact public identity. The Lean proof
uses equalities of natural-number sums, avoiding truncated subtraction and any
logarithmic cutoff selection.

## Relationship to existing work

The pinned-source audit found no exact instance of this universal identity in
Mathlib or the inspected local checked helpers. `API-AUDIT.json` records the
scope and exact source hashes; it makes no global novelty claim.

The old checked `CarryCompression.lean` proves `high_block_mod` and a pointwise
carry equivalence under `2j<P`. It did not prove the full no-incoming-carry
valuation identity. The new universal theorem supplies that specialization and
also accounts for the incoming boundary carry. No old helper is modified,
imported, or recompiled by this certificate.

## Research scope

This is a complementary finite valuation theorem. It does not construct an
endpoint that simultaneously pays every prime divisor of a descending-factorial
window, prove the Erdős 396 catalog parent, certify target availability, or
duplicate PR 117277. A finite set of controllable primes does not resolve the
unbounded-prime existence problem identified in the ordinary w06 review.

The final source, author verification metadata, and independent review bind the
exact checked bytes. Only the pinned runtime is used, under a shared lock with
one Lean thread. No build, dependency download, new axiom, `sorry`, or native
decision procedure is part of the proof.
