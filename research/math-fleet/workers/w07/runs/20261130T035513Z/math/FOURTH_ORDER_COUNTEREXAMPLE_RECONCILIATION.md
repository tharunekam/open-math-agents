# Reconciliation: a whole fourth-order group is negative

The proposed sufficient condition H in the frozen w07 moment note is false.
This does not refute the nonnegativity of the complete cyclotomic average.

## Same-repository coordination

The active w10 work reported a counterexample at degree 106 in
`research/math-fleet/workers/w10/runs/20261130T040152Z/fourth-order-counterexample`,
on `tharunekam/open-math-agents` at commit
`9ce33c73cbe0b4175331ca7e02b642dc1fcd199f`.
The w07 continuation then reproduced that exact degree using its own frozen
fourth-order implementation, without extending the search range.

## Exact independent reproduction

There are 8,505 partitions of 106 into four positive parts, independently
checked against the coefficient of
\(X^4/\prod_{j=1}^{4}(1-X^j)\). Of these, 2,288 have negative contributions.
For every partition, the closed local moment formula was also checked against
the direct prime-power Ramanujan sum with exponents through
\(v_p(106)+1\). The two calculations agreed for all 8,505 partitions.

Their exact sum is

\[
E_{4,106}=
-\frac{
795980688003721797219361125442100656127118237094876034660696202765136692072899
}{
362323737671952045531017870469653322530394732933561028386350544445361995776000000
}<0.
\]

The largest negative individual contribution comes from
\((7,11,11,77)\), and equals \(-42527/12522048\).
Exact subtotals, counts and source hashes are in
`reproduce_fourth_order_106.json`; its executable reproduction is
`reproduce_fourth_order_106.py`. The latter uses the unchanged
`fourth_order_probe.py` for a second formula and an independent partition count.

## Consequences and remaining target

The old bounded w07 cases remain accurate as recorded: each of those thirteen
fourth-order groups was positive. They did not include degree 106, and they
never established H. This new exact counterexample rules out proving the
general target by asserting that every even logarithmic order is nonnegative.

The full normalized mean is the sum of all even orders. A negative single
order does not determine that sum's sign. The remaining valid moment strategy
must bound cancellations between orders, including this negative fourth-order
group, rather than discard every order after the positive second-order term.
Likewise, any independently proved near-diagonal positive strip is only a
partial result and does not restore H.

No integrality proof uses H or any coefficient sign assumption. The 198-target
integrality candidate and its literal guard are unchanged by this result.
This is an exact rational computation with a reviewed ordinary formula;
it has not been checked by Lean and makes no claim about the historical status
of the general sign problem.
