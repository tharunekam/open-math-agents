# Finite CRT integration: concrete Lean candidate

## Status

This is a separate follow-on to UniformPayableResidue: five fully written new
theorems, an explicit period definition, five original-statement guards, and
axiom-print requests. It is not compiled. The dependency on the new uniform
residue helper is also awaiting its own compiler result. No verification,
catalog closure, or global Erdős 396 witness is asserted by this packet.

All remote inputs are from `tharunekam/open-math-agents`. No remote mutation,
comment, workflow dispatch, or rerun was performed by this subagent.

## Ownership boundary

The read-only control observed revision 128, updated
2026-11-30T04:17:03.415000Z, with CONTROL Git blob
`0665893b2aeabe80e13e3991dd244a19f0bc2a02`. It retained our w06 generation-4
run `w06-complementary-lean-7cf1dcf2-f795-4b3e-bd68-1c5966f2a8e2`, then expiring
2026-11-30T05:44:39.546075Z. Current inspected w05 material concerned
structural/catalog work; w10's current work concerned A086811 verification;
w06's prior recorded requests were the generic progression obstruction and
carry-count recurrence. No competing exact finite-CRT integration layer was
found in those bounded checkpoint reads. This is not an exhaustive claim
about every uncommitted activity.

The owner's four progression-obstruction declarations are untouched and are
not reproduced here. The finite carry-count matrix is a separate proposal.

## Exact theorem supplied

Given positive integers M,L, a natural alignment residue a, disjoint finite
sets of paid and avoided primes, positive exponents e(p) and offsets j(p)<L
for each paid prime, assume every selected prime exceeds L and is coprime
to M. Define

    T = M * product_{p in paid} p^(2e(p)) * product_{p in avoided} p.

The source constructs A with 0<=A<T such that every n=A+T*t with n>=L:

- lies in the alignment class a modulo M;
- has exact window valuation e(p) at every paid prime p, with that whole
  valuation paid by centralBinom n;
- has zero window valuation at every avoided prime.

It then proves arbitrarily large endpoints, explicitly taking
n=A+T*(B+L+1) for a requested bound B. The sets may be empty, M may be one,
and different paid primes may have the same offset. Binary selected primes
are permitted when L=1. All natural subtraction and positive-window
hypotheses are explicit.

The theorem speaks only about the specified finite prime sets. No premise
asserts a global witness and no conclusion quantifies over all prime divisors
of the window.

## Construction and dependency order

1. `prime_power_residue_class` invokes the actual
   `Nat.chineseRemainderOfFinset` interface on the selected prime powers.
   Pairwise coprimality follows from distinct primes and `.pow_left` /
   `.pow_right`. It then uses `Nat.chineseRemainder` to combine the resulting
   class with M. Reducing the witness modulo the explicit combined product
   gives the bounded canonical residue. Empty products remain one.
2. `window_payment_of_modEq` turns the congruence
   n congruent to p^e*(p^e-1)+j modulo p^(2e) into the natural divisibility
   interface `p^(2e) | (n-j)+p^e`, then invokes the new uniform-window lemma.
3. `window_avoidance_of_modEq` proves that n congruent to p-1 modulo p
   avoids every positive factor of a window shorter than p.
4. `finite_prime_payment_class` specializes the finite CRT construction to
   the paid and avoided data, identifies its product with the stated T,
   and projects every lift's congruence to the individual prime powers.
5. `finite_prime_payments_above` chooses the explicit large lift and derives
   the all-threshold statement.

This is a concrete invocation of generic CRT, not an assumption that a
desired CRT witness or global endpoint exists.

## API provenance

`API_SOURCES.json` binds exact same-repository proof paths and Git blobs at
commit `099722dca5e971ba29f07a895f7290f7c256ce93`. In particular:

- `proofs/oeis-a260576.lean` and `proofs/oeis-a269427.lean` show the exact
  arguments and returned property for `Nat.chineseRemainderOfFinset`.
- `proofs/oeis-a182208.lean` shows binary CRT destructuring.
- `proofs/oeis-a253258.lean` shows the exact coprime-power APIs.
- `proofs/oeis-a088212.lean` shows congruence projection and divisor transport.

These observations establish concrete API usage in the selected repository;
they are not a compiler check against the pinned dependency version. No
outside Mathlib repository or documentation was accessed.

## Source assembly and next validation

`FinitePrimeCRT.lean` concatenates the revision-2 standalone
UniformPayableResidue source (SHA256
`ffe0e60bbe0d773432fdbeda8eeac827fbb9932ec149eca68c33f400c9e2614f`)
and `FinitePrimeCRT.append.lean`. The audit appends the five statement guards.
The class guard spells out the product period literally, protecting it from
an accidental weakening of the source definition.

If real compiler diagnostics require a repair to the uniform-residue
dependency, first preserve that separately reviewed result and then reassemble
this packet against its new exact hash. Do not edit the parent's frozen source
implicitly. The finite-CRT extension requires its own independent statement
review and actual compilation, preserving source hashes, compiler version,
exit code, diagnostics and all actual axiom lists.

Previously checked BoundaryCarry declarations and the four uniform-residue
helpers are dependency work, not five additional results of this packet.
No numerical scan or duplicated finite test run was performed for this layer.
