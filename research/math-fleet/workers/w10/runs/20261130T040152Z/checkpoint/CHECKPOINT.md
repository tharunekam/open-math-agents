# Checked general-M rational integrality and the remaining sign problem

## Completed mathematical result

The exact standalone Lean source now proves
\[
\exists z\in\mathbb Z,\qquad
M\sum_{d\mid M}
\frac{[X^n]\Phi_d(X)+[X^n]\Phi_{dq}(X)}{2d}=z
\quad\text{in }\mathbb Q,
\]
under the ten explicit numerical hypotheses
\[
M>0,\quad 4\mid M,\quad
\ell\text{ prime},\quad\ell\text{ odd},\quad
\ell\mid M,\quad\ell^2\nmid M,\quad
q\text{ prime},\quad q\nmid M,\quad n<2\ell,\quad n<q.
\]

The final declaration is
OMA.Research.A086811.RationalIntegrality.cyclotomic_average_is_int.
It assumes no partition identity, coefficient congruence, even numerator,
or integer-valued rational average: those facts are proved in the dependency
chain.

The theorem connects the actual divisor partition, its integer weights,
the low-degree cyclotomic coefficient identity, the finite parity-sum
argument, and the existing exact rational normalization. The previously
failed antidiagonal API reference was corrected without changing its
mathematical statement or guards. The failed version and its diagnostics
remain preserved.

## Actual compiler evidence

All selected successful declarations and their explicit expected-type
guards were compiled by the pinned Lean compiler. Every requested axiom
report was present and contained only propext, Classical.choice, and
Quot.sound, or a subset of those axioms.

| Layer | Selected source declarations | Matching guards | Actual hosted run |
| --- | ---: | ---: | --- |
| Original finite parity helper | 6 | 6 | [46351881844](https://github.com/tharunekam/open-math-agents/actions/runs/46351881844) |
| Corrected cyclotomic coefficient identity | 8 | 8 | [46353128720](https://github.com/tharunekam/open-math-agents/actions/runs/46353128720) |
| Concrete divisor pairing and weights | 10 | 10 | Same second run |
| Complete conditional numerator parity | 2 | 2 | [46353869883](https://github.com/tharunekam/open-math-agents/actions/runs/46353869883) |
| Literal rational expression and integer witness | 3 | 3 | [46354642286](https://github.com/tharunekam/open-math-agents/actions/runs/46354642286) |
| **Selected declarations in this pipeline** | **29** | **29** | |

The first run had an overall failure because the original coefficient
module failed; its six parity declarations still have a complete successful
individual verdict. The corrected module passed in the second run.

These counts describe selected declarations checked in this pipeline.
They are not counts of solved catalogue problems or novel mathematical
results. The original parity helper is also present in the owner's
concurrent verification, so these counts must not be added to the owner's
counts as though they were disjoint.

Compiler and library identities:

- Lean 4.33.1, compiler commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6.
- Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474.
- Public dependency project commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53.

The downloaded artifact digests, every manifest entry, exact request bytes,
source Git blobs and SHA-256 hashes, assembled compiler inputs, compiler
exits, complete axiom reports, and unchanged before/after runtime identities
were checked independently. Full text artifacts and the consumer checks
are retained under the four kernel-evidence batch directories.

## Ready sources and integration

The complete standalone rational source and its review are in
[batch4](../helper-checks/a086811/batch4/). Its source SHA-256 is
5a9509f526f5110e602be360a1869a9980063724f6129a5b03b624bf4d708cb9.
The compilation request pins source commit
ed343bae2574994e74edf88463531c5eb3459fea.

The source is intentionally self-contained for verification. When integrating
it into the owner's existing module tree, define each shared namespace and
declaration once. Reuse the separate coefficient/divisor components and the
new integration tails with the existing parity and normalization modules;
do not import the monolithic assembly alongside modules that redefine its
embedded declarations. Any changed import assembly needs the owner's own
compiler check.

The preserved assembly records show exactly which import lines were removed
and which component body bytes were embedded. No normalization proof was
silently replaced by a new assumption.

## Main-worker coordination

At same-repository owner checkpoint
73d94c27c5b29b2a1b3be86110e3b24dc54e4656, w07 explicitly planned to connect
the checked w10 coefficient, divisor and numerator helpers to its primorial
arithmetic. Its 52-declaration extension subsequently had a successful
[CI run 46355178180](https://github.com/tharunekam/open-math-agents/actions/runs/46355178180).
This is an observed owner CI status; the owner's own review and evidence
govern the complete scope of that extension.

The target specialization remains with w07: construct the numerical inputs
for M=n*primorial(n), handle the index-two endpoint, and complete the odd-index
or all-index route. This general-M theorem does not by itself certify those
remaining applications.

## Nonnegativity remains a separate obligation

The sign audit supplies an independently checked obstruction to ungrouped
termwise positivity. At n=10, M=2100 and q=11, two even-length partition
contributions are -400/9 and -50, while the complete average equals 1116.
A general negative-moment factorization explains an infinite family of such
negative individual terms.

The main worker independently has the same degree-10 obstruction and the
same even-order formulation. Our audit is corroborating evidence, with
independent full-polynomial arithmetic and an explicit low-degree endpoint
check. It is not counted as another fleet discovery. The bounded regrouping
probe through 32 proves no universal inequality.

The next investigation went beyond those bounded checks and found a
negative **complete fourth-order component at index 106**. The two independent
exact computations agree. One enumerates 8,505 partitions using the reviewed
local factor; the other enumerates all 187,460 ordered positive compositions
and uses direct prime-power Ramanujan Möbius sums.

An exact integer enclosure is
\[
-\frac{2200776}{10^9}\le E_{4,106}\le
-\frac{2192271}{10^9}<0.
\]

This refutes the owner's proposed sufficient condition that every complete
even-order component is nonnegative. It is a stronger obstruction than the
negative individual terms at index 10. The complete exact rational,
reproduction scripts, and independent formula/scaling review are supplied
in the fourth-order-counterexample packet. This arithmetic result is not
labelled Lean-checked.

The full target concerns the sum over all even orders. Its sign remains
unresolved here. Further work must control cancellation between orders or
use a different representation.

## Scope and publication

All project mutations in this continuation are confined to
tharunekam/open-math-agents. Other project repositories were not refreshed
or modified. Source reuse is from this same repository; the compiler uses
pinned public Lean/Mathlib dependencies. The sign notes use public mathematical
references and locally derived exact arithmetic.

Outgoing files were inspected for identifiable credentials, private
conversation links, unrelated project content, and proprietary material.
The audit's bounded scope is recorded separately; it is not a guarantee
about all repository history or sources outside the inspected publication.

No official catalogue checker acceptance, new submission, catalogue closure,
or resolution of the complete A086811 conjecture is asserted.
