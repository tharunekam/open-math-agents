# Matching-pool multiplicity to row and column credit

## Status and non-duplication boundary

This isolated packet contains seven fully written public Lean theorem
candidates, four private auxiliaries, seven named original-statement guards,
and fourteen axiom-print requests. It is **UNCOMPILED**. No numerical test,
new kernel verification, exact H2 proof, or catalog closure is asserted.
Root owns the w06 publication and verification queue. No remote mutation or
external repository/API lookup was performed for this packet. The frozen
budget, potential, incidence, and CRT sources were not modified.

### Revision 2: repair against actual compiler diagnostics

The first actual matching-damage attempt, run `46360777107`, rejected the
original source at three sites within `row_damage_sum_le`. Revision 2 makes
only two source edits: the private natural-indicator lemma now accepts
`[DecidablePred predicate]`, resolving the two concrete decision-instance
mismatches, and the final row simplification permits the standard simp set
to normalize the remaining natural-number cast. The weighted-indicator
helper is unchanged. All seven public statement headers, the literal author
guard, and the declaration map are byte-identical to revision 1.

The actual original log already has clean source/guard axiom reports for the
five column and grouping declarations. The helper as a whole was rejected;
no accepted-helper or rerun success is claimed for this repair. The revised
source is frozen for independent review and an actual compiler rerun. Its
exact prior artifact, diff, and hashes are recorded in `REPAIR_FREEZE.json`.

Before development, the actual local copy of
`fleet_w01_w05/FactorRelationBridgeCheck.lean` was read. Its checked helper
`FleetFactorBridge.exists_matching_pool_of_cut` returns a finite pool P of
bijections with:

- P.card = k and P.Nonempty;
- legality of every selected endpoint pair in the original edge system;
- `(P.filter (fun f => f x = y)).card <= 1` for every x,y;
- individual uniform edge frequency at most 1/k.

It does not return the row-label aggregate, weighted column aggregate, label
grouping, or eligibility-preserving credit inequalities below. This packet
consumes its exact multiplicity conjunct; it does not reprove factor
existence, regular decomposition, or construction of the matching pool.
The checked helper's existing exact source hash is bound in SOURCE_FREEZE.

## Exact row bound

Let P be a finite set of bijections X -> Y, S a finite token set, label:X->K,
and R a finite destination set. Suppose every endpoint pair (x,y) appears
in at most one member of P. For a label k, the source proves the natural
cardinality inequality

    sum_{f in P} #{x in S : label(x)=k and f(x) in R}
      <= #{x in S : label(x)=k} * #R.

For fixed x, evaluation f -> f(x) is injective on the options sending x into
R: equal images would put both options in the same endpoint filter, whose
cardinality is at most one. Its image is a subset of R. Summing this bound
over the exact label fiber gives the result. The proof keeps natural counts
until the real-valued credit corollary.

## Weighted column bound and exact column interpretation

For fixed y and nonnegative label weights, the source proves

    sum_{f in P} sum_{x in S} 1[f(x)=y] * weight(label(x))
      <= sum_{x in S} weight(label(x)).

The proof exchanges two finite sums, rewrites each inner sum as its endpoint
filter cardinality times the weight, and uses multiplicity <= 1. The sign
condition on weights is explicit and necessary for this multiplication.
No independence of matching edges or options is assumed.

When S is the full finite token type, a separate exact identity identifies
the per-option column expression with

    weight(label(f.symm(y))).

Thus the finite-sum expression is precisely the weight of the one token sent
to y. The identity itself needs no nonnegativity assumption.

## Label grouping with eligibility preserved

Given an explicit finite set of labels covering label(S), the source proves

    sum_{x in S} weight(label(x))
      = sum_{k in labels} #fiber_S(k) * weight(k).

The cover hypothesis is stated, rather than silently assuming that the
entire label type is finite. This identity holds for arbitrary real weights.

The stronger column aggregate also accepts a predicate eligible(k), and
requires actual selected endpoints to satisfy it:

    f in P, x in S, f(x)=y  ==>  eligible(label(x)).

It concludes

    sum_{f in P} columnDamage(f,y)
      <= sum_{k in labels} if eligible(k)
           then #fiber_S(k)*weight(k) else 0.

The proof masks the weights by the eligibility predicate. Legality shows
that this does not change any actual column contribution; grouping the
masked weights retains the predicate on the right side.

## Direct interface to the potential mean premise

Two credit corollaries assume P.Nonempty and `1/(P.card:Real) <= beta`.
They prove the exact unnormalized finite-average form

    sum_{f in P} damage(f) <= P.card * credit,

with row credit beta times the row fiber-cardinality/destination-cardinality
product, or column credit beta times the eligibility-preserving grouped sum.
This is the premise used by finite potential averaging. No probability
space, random-variable independence, or duplicated indexed option is added.

The nonempty-pool assumption is used to establish a positive denominator.
The raw sum bounds and grouping identity also allow empty finite sets. The
credit corollaries do not silently interpret an empty pool as a distribution.

## H2 application and chronological freeze

At stage u and future host v, instantiate S with the actual leaf-token type
L_u and the label with its guest. The token-fiber identification gives
#fiber_u(k)=w(u,k). Let beta=beta_0=4/(mu*p*n), after deriving the reciprocal
pool-cardinality bound from the local factor degree.

For the row test (v,k), use the destination subset of D_u whose ambient
destinations lie in D_v. Endpoint legality already puts label-k destinations
in A_k. The row credit is therefore at most

    beta_0 * w(u,k) * |D_u intersect D_v|.

For a column test (v,y), first split on y in D_u. If y is outside D_u, both
its stage increment and its stage credit are zero. If y belongs to D_u,
use its corresponding element of the destination subtype, take

    weight(k) = w(v,k),
    eligible(k) = (y in A_k),

and obtain credit at most

    beta_0 * sum_{k : y in A_k} w(u,k)*w(v,k).

The eligibility predicate is retained in the formal right side. When summing
credits over stages, H9 may therefore be applied only to the labels for which
its original premise y in A_k holds. It must not be promoted to a universal
bound for all labels.

**Freeze each test at its own host:** the above increments and credits apply
only at stages u < v. For u >= v, define both as zero. In particular, the
overlap estimate H7 is used only after u < v gives u != v. No distinct-host
estimate is asserted at u=v. Zero frozen-stage increments satisfy the mean
premise directly. The generic finite-sum theorems do not replace or remove
these chronology conditions from the application.

The packet does not prove the total row/column credit estimates over all
hosts, identify actual set updates with these damage expressions, prove
increment bounds, establish a local pool, or reconstruct the final guest
embeddings. It supplies their finite-pool aggregate interface.

## Files and verification

The seven public declarations, in namespace FleetMatchingDamage, are:

1. row_damage_sum_le
2. row_damage_credit_bound
3. weighted_column_damage_sum_le
4. column_damage_eq_preimage_weight
5. sum_label_weights_eq_sum_fibers
6. eligible_weighted_column_damage_sum_le
7. eligible_weighted_column_credit_bound

The guards spell out every source filter, label-cover and eligibility
hypothesis, nonnegative weight assumption, and reciprocal-pool bound.
`MatchingPoolDamageAudit.lean` is the source followed by these exact guards.

The counting proof uses `Finset.card_le_one` and
`Finset.card_image_of_injOn`, both observed in the actual checked factor
helper. Other finite-sum, coercion, and arithmetic steps still require real
elaboration against the repository's pinned Lean/Mathlib runtime. Preserve
all exact file hashes, compiler metadata and diagnostics, seven declaration
checks, and fourteen actual axiom lists before reporting kernel success.
