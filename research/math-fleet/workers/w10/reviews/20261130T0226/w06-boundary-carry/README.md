# Universal boundary-carry identity

This certificate formalizes a standard valuation identity for central binomial coefficients across a prime-power digit boundary. It completes a research formalization in this workspace; it makes **no mathematical novelty claim, catalog closure claim, or simultaneous all-prime witness claim**. The finite-prime CRT construction remains separately reviewed ordinary mathematics, not a theorem proved by this certificate.

The author has frozen [BoundaryCarry.lean](BoundaryCarry.lean), with final declaration `Research.Erdos396.BoundaryCarry.centralBinom_block_valuation`. The theorem and proof below match that source and [SPEC.md](SPEC.md). The complete source, author axiom audit, and independent full-statement guard all passed Lean. The [verification index](VERIFICATION.json) binds the exact bytes and evidence.

## Exact statement and notation

For a prime `p` and natural numbers `e,q,j` with `j<pᵉ`, put

\[
P=p^e,\qquad n=Pq+j,\qquad
V_p(x)=v_p\!\binom{2x}{x},\qquad
c=\left\lfloor\frac{2j}{p^e}\right\rfloor.
\]

Then the universal identity is

\[
\boxed{V_p(Pq+j)=V_p(j)+V_p(q)+c\,v_p(2q+1).}
\]

Since `0≤j<P`, the incoming carry `c` is either zero or one. The final valuation is that of the **positive integer `2q+1`**, not its central binomial coefficient. It measures the full possible propagation of the incoming carry and can be arbitrarily large for odd primes.

The Lean statement uses natural-number division and `Nat.factorization`:

```lean
theorem centralBinom_block_valuation {p e q j : ℕ}
    (hp : p.Prime) (hj : j < p^e) :
    (p^e*q+j).centralBinom.factorization p =
      j.centralBinom.factorization p + q.centralBinom.factorization p +
      (2*j / p^e) * (2*q+1).factorization p
```

All factorials and central binomial coefficients involved are positive, as is `2q+1`, so the totalized value of `Nat.factorization` at zero does not affect the result.

## Proof by factorial-block cancellation

Write `F(x)=vₚ(x!)`. Mathlib's one-digit Legendre recurrence gives

\[
F(x)=F(\lfloor x/p\rfloor)+\lfloor x/p\rfloor.
\]

Induction on `e` separates the low remainder and the scaled quotient:

\[
F(Pq+j)=F(Pq)+F(j),\qquad
F(Pq)=F(q)+qF(P).
\]

Combining them gives `factorial_block_valuation`:

\[
F(Pq+j)=F(j)+F(q)+qF(P).
\]

Now let `r=(2j) mod P`, so `2j=Pc+r`, `r<P`, and `2n=P(2q+c)+r`. Apply the block formula to `n`, `2n`, and `2j`. Because `c≤1`, `F(c)=0`. The block contributions cancel to give the equality of natural-number sums

\[
F(2n)+2F(j)+2F(q)=2F(n)+F(2j)+F(2q+c).
\]

The two supporting identities are

\[
V_p(x)+2F(x)=F(2x),\qquad
F(2q+c)=F(2q)+c\,v_p(2q+1).
\]

Substitution and cancellation yield the claimed universal identity. The proof uses no subtraction of natural valuations and no logarithmic carry cutoff. It derives the result for all allowed parameters, without a finite search.

| Declaration | Role |
|---|---|
| `factorial_valuation_div` | One-digit recurrence from existing Mathlib facts |
| `factorial_block_remainder` | Separate the remainder below `pᵉ` |
| `factorial_prime_power_mul` | Separate the scaled quotient |
| `factorial_block_valuation` | Combine those two decompositions |
| `centralBinom_factorization_identity` | Central-binomial factorial product identity |
| `factorial_small_carry` | Factorial correction for `c≤1` |
| `centralBinom_block_valuation` | Complete universal boundary-carry identity |

The two supporting factorial identities are also preserved in [CentralBinomValuationIdentity.lean](CentralBinomValuationIdentity.lean), with their [successful check log](CentralBinomValuationIdentity.check.log) and [verification metadata](CentralBinomValuationIdentity.verification.json). Their bodies are integrated into the self-contained combined source, which imports only `Mathlib`.

## Boundary cases and improvement over the old helper

| Case | Consequence of the universal statement |
|---|---|
| `e=0` | `P=1`, `j=0`, and `c=0`; both sides reduce to `Vₚ(q)`. |
| `p=2` | `2q+1` is odd, so the correction is zero even when `c=1`. |
| `q=0` | `vₚ(1)=0` and `n=j`. |
| `j=0` | `Vₚ(pᵉq)=Vₚ(q)`. |
| `2j<P` | No incoming carry: `Vₚ(Pq+j)=Vₚ(j)+Vₚ(q)`. |
| `2j≥P` | The complete correction `vₚ(2q+1)` is retained. |

The older [CarryCompression.lean](https://github.com/tharunekam/open-math-agents/blob/bb3fa192430a40b6051f0614d9b061c81cb77c60/research/math-fleet/workers/w10/reviews/20261129/w06/CarryCompression.lean) proves a remainder identity and a **pointwise** high-block carry equivalence under `2j<P`. Its [verification record](https://github.com/tharunekam/open-math-agents/blob/bb3fa192430a40b6051f0614d9b061c81cb77c60/research/math-fleet/workers/w10/reviews/20261129/w06/VERIFICATION.json) explicitly leaves the complete valuation/cardinality equality open. This certificate supplies that equality and the incoming-carry case. It neither imports nor modifies the old helper. The [bounded API audit](API-AUDIT.json) found no exact existing statement in the inspected pinned sources; that finding is not a global novelty assessment.

## Reproduction and final evidence fields

The existing environment uses Lean **4.33.1**, Lean commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, and formal-conjectures host commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. To check the combined source with the provisioned dependencies:

```bash
source /workspace/scratch/4b675341ef51/lean-runtime/env.sh
export LEAN_NUM_THREADS=1
cd /workspace/scratch/4b675341ef51/lean-runtime/formal-conjectures
bash /workspace/scratch/4b675341ef51/parallel-system/tools/runtime_lock.sh \
  shared /workspace/scratch/4b675341ef51/lean-runtime -- \
  lake env lean \
  /workspace/scratch/4b675341ef51/progress/continue-20261130T0226/w06-boundary-carry/BoundaryCarry.lean
```

[BoundaryCarryAudit.lean](BoundaryCarryAudit.lean) appends the author axiom audit to the exact combined source and can be passed to the same command. The independent reviewer checks a separately written full-statement guard. These are pure Lean invocations under the common shared lock; no build or dependency update is required. No accepted check was rerun to prepare this README.

| Final evidence | Coordinator entry |
|---|---|
| Frozen combined source SHA256 | `19b10e83768b00b391f2f7b4a6ec038dc829bb91abc9cdf25edb7a3ae60f5a1b`; 5,514 bytes; [freeze record](SOURCE-FREEZE.json) |
| Combined compiler and author axiom-audit evidence | Exit 0; [metadata](BoundaryCarry.verification.json), [axiom log](BoundaryCarry.axioms.log) |
| Independent full-statement guard and kernel review | Passed on the first invocation, exit 0; [review](../w06-boundary-carry-review/REVIEW.md), [check metadata](../w06-boundary-carry-review/independent-kernel-check.json), [log](../w06-boundary-carry-review/independent-kernel-check.log) |

The author and independent audit sources contain the exact frozen source as an unchanged prefix, and all before/after source hashes match. The original theorem and reviewer-written guard use only `propext`, `Classical.choice`, and `Quot.sound`. No `sorryAx` or added axiom occurs. This is a kernel-checked universal research identity; the catalog-specific official submission checker was not invoked.

## Provenance and limits

The motivating w06 [ordinary research note](../w06-new-review/REVIEW.original.md) is pinned to commit `22fbf6cc7ca84c55611d67d75489ba2bc5c9b8dd`, Git blob `05c797d2819aa73c74292a04a0e5ae62affb8f77`, and SHA256 `5d96309467b7f9edb9aaf0ecbf0b3ca242922596fca164ff7697bec693807bb1`. Its [independent explanation](../w06-new-review/EXPLANATION.md) and [source review](../w06-new-review/source-review.json) validate the ordinary identity and finite-prime CRT argument, including the correction to the old helper's verification scope.

For finitely prescribed primes, the CRT argument fixes exact valuations of selected descending-window factors and lower bounds the corresponding central-binomial valuations throughout a progression. **That CRT theorem is not formalized in this certificate.** Unprescribed prime divisors can still appear. In particular, the complete universal identity does not provide the single endpoint paying all prime divisors required by `Erdos396.erdos_396.R1.H2.R1.H3.R4.H2`, or solve its parent problem. No catalog availability, closure, submission, acceptance, or novelty claim follows.
