# Independent review: universal boundary-carry identity

Reviewer: `eligible_sequence_target`, separate from the proof authors.

## Final disposition: independent acceptance

**PASS: independent mathematical review, complete frozen-source review, an original-statement guard, and a separate Lean kernel/axiom run.** There are no outstanding objections to the complete universal identity.

The accepted source is `w06-boundary-carry/BoundaryCarry.lean`, 5,514 bytes and 129 lines, SHA256 `19b10e83768b00b391f2f7b4a6ec038dc829bb91abc9cdf25edb7a3ae60f5a1b`. This reviewer did not edit it. The independent audit contains those exact bytes as an unchanged prefix followed by the previously prepared root-qualified universal guard. Its first actual Lean invocation exited zero at `2026-11-30T03:06:32.260949+00:00`, with no errors or warnings, under the shared runtime lock and `LEAN_NUM_THREADS=1`.

The source and audit hashes and exact-prefix equality remained unchanged before and after compilation. The audit SHA256 is `6365bea73bfb1e87c3bfe792c370e7393eb9099cf166ca09c3b38203d7e1df6c`. The log SHA256 is `4b7e129cbcd79bddf08b2589d3a624d11d7511ba7dfcdc4e4a1e0ba81b25f6ef`. Both the original theorem and the independent guard depend only on `propext`, `Classical.choice`, and `Quot.sound`.

The exact intended theorem is, for every natural `p,e,q,j`, assuming only `p.Prime` and `j<p^e`,

`factorization (centralBinom (p^e*q+j)) p = factorization (centralBinom j) p + factorization (centralBinom q) p + (2*j / p^e) * factorization (2*q+1) p`.

`IndependentGuard.appendix.lean` independently writes that entire statement with root-qualified `Nat`, `Prime`, `centralBinom`, and `factorization`, and invokes the public theorem `Research.Erdos396.BoundaryCarry.centralBinom_block_valuation`. It deliberately imposes no `e>0`, `q>0`, odd-prime assumption, or restriction excluding an incoming carry. The exact compiled guard therefore includes every requested boundary case through its universal quantifiers.

## Independent mathematical check

Let `P=p^e`, `n=Pq+j`, `F(x)=v_p(x!)`, and `V(x)=v_p(centralBinom x)`. All relevant factorials and central binomial coefficients are positive, as is `2q+1`, so the totalized behavior of `Nat.factorization` at zero is immaterial.

The factorial block relation is

`F(Pq+j) = F(j)+F(q)+q*F(P)` for `0≤j<P`.

It follows either by splitting the usual floor-quotient sum at exponent `e`, or by induction from `F(x)=F(x/p)+x/p`. For exponents at most `e`, divisibility of `P` by the smaller prime power separates the quotient of `Pq` from the quotient of `j`. For larger exponents, `j<P` cannot change the quotient belonging to `Pq`. In particular, `F(Pq+j)=F(Pq)+F(j)` and `F(Pq)=F(q)+qF(P)` are both valid.

Write `2j=Pc+s`, where `c=(2j)/P` and `s=(2j)%P`. Since `p` is prime, `P>0`; from `j<P` one gets `c∈{0,1}` and `s<P`. The exact block decompositions are

`2n=P*(2q+c)+s`, and `2j=P*c+s`.

Applying the factorial block relation to `n`, `2n`, and `2j`, and using `F(c)=0`, gives

`F(2n)+2F(j)+2F(q) = 2F(n)+F(2j)+F(2q+c)`.

This is an equality of natural-number sums; no truncated subtraction is needed.

The central-binomial factorial product identity gives `V(x)+2F(x)=F(2x)`. Also, because `c` is zero or one,

`F(2q+c)=F(2q)+c*v_p(2q+1)`.

Substitution and cancellation yield exactly

`V(n)=V(j)+V(q)+c*v_p(2q+1)`.

The correction term includes an arbitrarily long chain of propagated boundary carries. It is not merely a one-carry upper bound or an inequality.

## Boundary cases and quantifiers

- `e=0`: `P=1`, so `j=0` and `c=0`; the identity reduces to the valuation of `centralBinom q`.
- `p=2`: the correction factor is the valuation of the odd positive integer `2q+1`, hence zero, even if `c=1`.
- `q=0`: the correction factor is the valuation of `1`, hence zero, and `n=j`.
- `j=0`: there is no incoming carry, and the identity gives invariance under appending zero base-`p` digits.
- `c=1`: the complete valuation of `2q+1` is retained, with no bounded-chain assumption.

Primality excludes `p=0,1`, guarantees a nonzero divisor `P`, and supplies the factorial valuation laws. No other restrictions are mathematically necessary.

## Provenance and research scope

The ordinary w06 note is pinned by commit `22fbf6cc7ca84c55611d67d75489ba2bc5c9b8dd`, Git blob `05c797d2819aa73c74292a04a0e5ae62affb8f77`, and SHA256 `5d96309467b7f9edb9aaf0ecbf0b3ca242922596fca164ff7697bec693807bb1`. It is available locally as `w06-new-review/REVIEW.original.md`. The independent algebra review `w06-new-review/EXPLANATION.md` was read, including its verification-scope correction.

The old `CarryCompression` certificate proves `high_block_mod` and the pointwise no-incoming-carry equivalence `high_block_carry_iff`; it does not already prove the full valuation identity. Calling that older result a checked valuation identity would overstate its scope. The newly accepted theorem closes this particular research-formalization gap.

The author's `w06-boundary-carry/API-AUDIT.json` records that no exact existing statement was found in the inspected pinned Mathlib and local helper sources. This is a bounded source audit, not a global novelty claim. This reviewer did not repeat old endpoint searches or recompile already verified helper bytes.

The complete universal identity does not construct one endpoint paying all prime divisors simultaneously in the Erdős 396 reduction. The finite-prime CRT construction and the remaining unbounded-prime existence problem retain their separate scopes. No catalog completion, submission, acceptance, or refreshed target eligibility is claimed.

## Complete source and kernel review

The frozen source imports only `Mathlib`. It contains the one-digit factorial valuation recurrence, an induction proving the block-remainder lemma, a prime-power scaling induction, their combined factorial decomposition, the central-binomial factorial identity, the zero-or-one carry increment, and the final universal theorem. Every auxiliary hypothesis needed in the final proof is established there: `p^e>0`, the remainder bound, `c≤1`, both Euclidean-division identities, and `F(c)=0`. The theorem neither assumes a no-incoming-carry condition nor loses the zero exponent or binary prime case.

The direct source review and token scan found no placeholders, new axioms, unsafe code, native decision procedures, or metaprogramming declarations. The final `nlinarith` step uses only the proved additive equalities. No finite testing, old helper recompilation, or new Kummer cardinality theorem is substituted for the universal proof.

The independent guard was written before the final source freeze and compiled without any guard repair. Its type contains only the intended natural-number variables and the two permitted hypotheses. The audit prints axiom dependencies for both the original theorem and that exact-statement guard; both reports account for only the standard axioms named above.

Artifacts in this review directory:

- `REVIEW.json`: machine-readable final acceptance and scope.
- `IndependentGuard.appendix.lean`: reviewer-written original-statement assertion.
- `BoundaryCarryIndependentAudit.lean`: exact source prefix plus assertion and axiom commands.
- `independent-kernel-check.json`: invocation, timestamps, hashes, and parsed axiom reports.
- `independent-kernel-check.log`: actual independent Lean output.

No runtime build, dependency download, source repair, external claim, submission, or timer change occurred during this review. This is a completed, independently kernel-checked research identity, with no catalog-solution credit attached.
