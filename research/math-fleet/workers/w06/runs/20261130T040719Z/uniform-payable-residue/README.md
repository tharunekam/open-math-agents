# Uniform payable residue: new Lean helper candidate

## Status and purpose

This packet contains four fully written new Lean proofs and four exact-type
guards. It has not yet been compiled or axiom-audited. The old checked source
is preserved byte for byte; that earlier verification does not certify this
extension. There is no new catalog claim, submission, or acceptance.

The packet supplies the single-prime bridge for the previously documented
finite-CRT construction. It does not reimplement the active owner's generic
progression-obstruction lemmas or the proposed carry-counting recurrence.

## Ownership and source observations

The read-only control snapshot was commit
`11c8cf0c864ccf0e747680415ec230df76109a59`, revision 114, updated
2026-11-30T04:04:52.863690Z. w06 had no live lease, generation 3. w10 had
generation-4 lease `w10-kernel-helper-20261130T035618Z-root`, expiring
2026-11-30T05:31:52Z, for A086811 helper verification. The coordinating root
subsequently reported acquiring and reading back the new complementary w06
lease at revision 116: run
`w06-complementary-lean-7cf1dcf2-f795-4b3e-bd68-1c5966f2a8e2`, generation 4,
target null, expiring 2026-11-30T05:37:19Z. This subagent performed no remote
mutation and does not independently claim that later lease readback.

The observed w06 head was
`5b80d3f942ada539f7ada1de3923b6a08ee2a03b`; it still identifies
`runs/20261130T032532Z/crt-obstruction/ProgressionObstruction.lean`
(SHA256 `3bb28ba81ef9d59092f47730996d4c3e40ea43e31227d2da151f3cd2b47dc739`)
as uncompiled, with verification requested to w10. Its `NEXT_LEMMA.md`
proposes finite carry-count matrix enumeration, also not Lean-checked.
Neither is duplicated here.

The observed w10 head was
`cbbaa0db7f2dbe0348617f1d7e875815fdf554ff`; its current work is the A086811
pairing/coefficient bridge. No uniform payable-residue formalization was
recorded in either inspected checkpoint.

All remote reads were confined to `tharunekam/open-math-agents`. The only
additional local source inspected was the same repository's
`research/hourly-lean/erdos396/HalfWindowPayment.lean`, which exhibits the
existing `Nat.succ_dvd_centralBinom` API and the window-factorization pattern.
No other workspace, repository, or private source was accessed.

## Frozen checked dependency

`BoundaryCarry.lean` is the exact source at:

https://github.com/tharunekam/open-math-agents/blob/c5d8bcb83f815fd6bb5e8e19ae830681c58f075d/research/math-fleet/workers/w10/reviews/20261130T0226/w06-boundary-carry/BoundaryCarry.lean

Git blob: `db754515751af31d1427723b99320b97db6a4f1b`.
SHA256: `19b10e83768b00b391f2f7b4a6ec038dc829bb91abc9cdf25edb7a3ae60f5a1b`.
Bytes: 5514.

The recorded checked runtime is Lean 4.33.1 / Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`. The reusable declaration is
`Research.Erdos396.BoundaryCarry.centralBinom_block_valuation`.

## New proof chain

1. `quotient_successor_payment`: if p is prime, j<p^e and p^e divides q+1,
   then the p-adic valuation of centralBinom(p^e*q+j) is at least e.
   Catalan divisibility `(q+1) | centralBinom q` provides the quotient
   valuation; the checked boundary identity adds only nonnegative terms.
   This avoids a separate formal proof of V_p(p^e-1)=e.
2. `uniform_payable_residue`: for e>0, j<p and j<n, the natural
   divisibility hypothesis `p^(2*e) | (n-j)+p^e` yields exact offset
   valuation e and binomial valuation at least e. This hypothesis is the
   integer congruence n congruent to j-p^e modulo p^(2e). The proof extracts
   n-j=p^e*q, cancels a positive p^e, proves p^e divides q+1, and shows p
   cannot divide q. The positivity and subtraction hypotheses are explicit.
3. `uniform_payable_window`: if j<L<p and L<=n, that offset is the only
   p-divisible window factor. A finite product factorization gives exact
   window cost e and payment by centralBinom n. Every factor is positive.
4. `uniform_payable_progression`: every explicit endpoint
   n=p^(2e)*t+p^e*(p^e-1)+j, for t>=0, has those exact local guarantees.
   This provides natural nonnegative representatives without negative
   residues or an implicit modular subtraction convention.

All four statements allow p=2 where their hypotheses permit it. Only the
first transfer theorem allows e=0. The window theorem implies L>0 through
j<L. No squarefree assumption is used.

## Build order and review handoff

`UniformPayableResidue.lean` is the exact concatenation of
`BoundaryCarry.lean` and `UniformPayableResidue.append.lean`.
`UniformPayableResidueAudit.lean` appends `UniformPayableResidue.guard.lean`
to that standalone source. It requests actual axiom lists for the four new
theorems and four guards. `UniformPayableResidue.declarations.json` lists
their exact names in the same format as w10's current helper packets.

The author prepared these guards; they are not an independent review.
Before any checked claim, independently review the exact frozen statements,
compile the audit under the pinned runtime, and preserve compiler version,
exit code, all diagnostics, actual axiom lists, and source hashes. A compiler
repair must preserve these original types and receive refreshed review.
Previously checked prefix declarations must not be counted as new results.

This packet supplies neither the full finite CRT assembly in Lean nor a
global endpoint paying every prime. It is a standalone local theorem that
can be checked now and used by those later constructions.
