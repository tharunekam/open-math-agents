# Independent review: finite incidence second moment

## Verdict and scope

**Ordinary mathematical review: PASS. Statement-guard review: PASS. Source
inspection: PASS with no definite elaboration defect found. Kernel status:
UNCOMPILED.** No compiler or numerical test was run by this reviewer. This is
an independent review of a different agent's source, not an author check.

The four public statements are valid under exactly their displayed hypotheses.
The source provides a coherent proof of the finite incidence second-moment
bridge. It does not by itself prove the graph embedding hypotheses, the exact
Erdos743 H2 catalog target, or its parent target. No catalog closure is endorsed.

All inspected inputs are the three files in the current shared workspace at
`/workspace/scratch/0e6db77b5388/fleet_w01_w05/h2-incidence-continuation`.
No author file was edited and no remote read or mutation was performed for
this review.

## Exact reviewed files

| File | Bytes | SHA256 |
| --- | ---: | --- |
| `FiniteIncidenceSecondMoment.lean` | 10301 | `03636edb331d0edacd79aa536ab81455b1b3a383e2207e156eb64ba2d2d937dd` |
| `FiniteIncidenceSecondMomentGuard.lean` | 3301 | `6c77b3d5f26657748fa1911483be2a75c2fe6bb1dceb7c26f0162bd84b8bb51d` |
| `declarations.json` | 575 | `3672612cca1215da26ba364a268196ef3be0fbe580c2c34b3ae1f5fbe1cbf483` |

The source imports `Mathlib` and defines four public theorems plus two private
auxiliary theorems. The metadata names exactly four public theorem/guard pairs;
the guard contains exactly eight axiom-print requests, one for each source
theorem and its named guard. Actual axiom lists remain unavailable until
compilation.

## Statements reviewed

1. `FleetIncidence.same_label_ordered_pairs_le` bounds the filtered cardinality
   of `S.product S` by `W * S.card` from the label-fiber cap.
2. `FleetIncidence.sum_column_sq_eq_sum_codegrees` expands squared column sums
   as the sum of every ordered row inner product.
3. `FleetIncidence.matrix_second_moment_bound` derives the stated centered
   second moment from row lower bounds, codegree upper bounds, the fiber cap,
   and the upper bound on `T.card`.
4. `FleetIncidence.incidence_second_moment_bound` specializes the matrix
   statement to the indicator of the relation `R`, with every cardinality
   explicitly identified.

## Relation/cardinality correspondence

For a relation `R : X -> Y -> Prop`, the matrix is the real-valued indicator
`a x y = if R x y then 1 else 0`. The private indicator-sum lemma is applied
to the same finite sets and predicates appearing in the stated hypotheses.
Consequently:

- A row sum over `T` is the cardinality of `T.filter (R x)`.
- A column sum over `S` is the cardinality of the vertices incident to that
  column's `y`.
- The product of two indicators is the indicator of their conjunction, so the
  row inner product is exactly the cardinality of the common-incidence filter.

The four cases of the two proposition tests establish the product identity.
There is no weighted-cardinality substitution, omitted incidence condition,
or independence premise. All cardinalities are cast to the reals before the
variance algebra. Classical decidability supplies the finset predicates and
introduces no extra mathematical hypothesis on `R`.

## Ordered pairs, same-label fibers, and the diagonal

Write `s = |S|` and

    b = sum_{x in S} sum_{x' in S} 1[label(x') = label(x)].

For each fixed `x`, the inner sum is the cardinality of the label fiber
`label(x)`, hence at most `W`. Summing gives `b <= W*s`.

Both source forms of this count are exact: the nested sum ranges over every
ordered pair, and the public cardinality theorem filters `S.product S` by
`label(pair.2) = label(pair.1)`. Every diagonal pair is included, as are all
distinct vertices with the same label. No factor of two, subtraction of `s`,
or unordered-pair normalization is missing. The codegree assumptions also
range over every ordered pair of actual members of `S`; in particular `hall`
includes the diagonal. Symmetry of codegree is true for the real matrix but
is not needed by this proof.

## Sign audit and the coefficient 4p

Let

    G = (1+p)*mu^2*m,
    H = (1+p)*mu*m,
    D_y = sum_{x in S} a(x,y).

The displayed assumptions `mu >= 0`, `p >= 0`, `m >= 0`, and `s >= 0`
imply `G >= 0`, `H >= 0`, and `2*mu*s >= 0`. Every multiplication of an
inequality by one of these quantities is therefore in the correct direction.

For different-label pairs, the codegree is at most `G`. For same-label pairs,
it is at most `H`, and hence at most `G+H` since `G >= 0`. Thus all pairs obey

    codegree(x,x') <= G + H*1[label(x') = label(x)].

This deliberately allows the baseline `G` on same-label pairs as well. It
does not compare `G` with `H` and therefore does not require `mu <= 1`.
Summing and using the fiber cap gives

    sum_y D_y^2 <= G*s^2 + H*W*s.

The row hypotheses imply

    sum_y D_y >= s*(1-p)*mu*m.

Multiplying this lower bound by `2*mu*s >= 0`, then subtracting, gives an
upper bound on the negative cross term. The proof's `sub_le_sub` application
uses exactly that orientation. No sign assumption on `1-p` is needed.
The cardinality bound on `T` is multiplied only by `mu^2*s^2 >= 0`.

Expanding the centered sum and applying those three bounds gives

    sum_y (D_y - mu*s)^2
      <= [(1+p) - 2*(1-p) + (1+p)]*mu^2*m*s^2 + H*W*s
       = 4*p*mu^2*m*s^2 + (1+p)*mu*m*W*s.

This independently reproduces the exact coefficient and all factors in the
source. Nonnegativity of matrix entries is unnecessary: the proof uses only
the displayed row and inner-product inequalities. Neither `p <= 1` nor a
separate `W >= 0` hypothesis is missing. The fiber-cap sum itself supplies
the required bound on `W*s`; multiplication uses `H >= 0`, not `W >= 0`.

## Edge cases

- `S` empty: both sides vanish, including the fiber-error term, regardless of
  any otherwise unconstrained `W`.
- `T` empty: the sum identities remain exact and the conditional hypotheses
  provide the needed bound. No division by either cardinality occurs.
- `mu = 0`: the second-moment bound has zero right side; the all-pairs
  hypothesis includes the diagonal and forces the relevant squared mass to
  be zero.
- `m = 0`: the size hypothesis implies `T` is empty, consistently with the
  zero bound.
- `p = 0`: the main quadratic error vanishes; the same-label term remains.
- `p > 1`: row lower bounds may be negative, but the nonnegative cross-term
  multiplier still gives the correct inequality direction.
- Empty label type or zero fiber cap: no positivity/inhabitedness assumption
  is silently used. The proof sums only over actual members of `S`.

## Lean source and guard assessment

The proof structure uses the expected finite-sum operations: indicator sums
via `Finset.sum_filter`, pair conversion via `Finset.sum_product`, expansion
via `Finset.sum_mul` and `Finset.mul_sum`, and reordering via
`Finset.sum_comm`. The squared-column identity keeps all three finite-sum
indices and matches the later codegree sum exactly. Real casts and
`nsmul_eq_mul` are used consistently for constant sums.

The different-label branch reverses the negated equality with `Ne.symm`,
matching the hypothesis's label orientation. The source then uses
`mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, and `sub_le_sub`
with appropriate signs and orientation, followed by polynomial normalization
with `ring`. The relation wrapper rewrites the exact row, column, and
codegree equalities. No `sorry`, `admit`, added axiom, unsafe definition, or
`native_decide` was observed in the reviewed source.

Each of the four named guards preserves the full original statement and
references the intended public declaration with `_root_`. The incidence
guard spells out every relation filter, the centered column expression, all
sign assumptions, both codegree conditions, and the exact `4*p` target. It
does not replace the result with a tautology or add a hypothesis equal to the
conclusion. The matrix guard retains arbitrary real entries.

No definite API or elaboration defect was identified by reading. This is not
confirmation that every tactic or library signature elaborates under the
pinned Lean/Mathlib runtime; actual compilation is still required. No source
fix is requested on the evidence available.

## Required next validation

Append the guard to the exact reviewed source, compile in the repository's
pinned Lean/Mathlib environment, and preserve source/audit hashes, compiler
version, exit code, diagnostics, all four declaration checks, and all eight
actual axiom outputs. Any source or guard edit requires rebinding this
review to the new exact bytes. Successful bridge verification must remain
separate from proof of the graph-specific H2 hypotheses and catalog closure.
