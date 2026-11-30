# Independent review: matching-pool aggregate damage

Reviewer: `/root/fleet_w01_w05`. Author: `/root/fleet_w06_w10`.

**Mathematical review: PASS. Exact guards: PASS. A decision-instance API risk
is flagged below. Kernel verification: UNCOMPILED.**

## Exact inputs

Directory: `fleet_w06_w10/continuation/matching_damage/`.

| File | SHA256 |
| --- | --- |
| `MatchingPoolDamage.lean` | `b00cf2bd8c42f87434e16759b56fe8ad6b54fd50cd2a96795adc2b4098803661` |
| `MatchingPoolDamage.guard.lean` | `d6ca8a274bd375f743890bfcc20d04839fa6d0492f1ba8dc472d27d482ca2ba4` |
| `MatchingPoolDamage.declarations.json` | `dec990cda157ee0d93b175ab8029a717150ebd7c5439a623ea7b66536bd8193c` |

All seven statements and guards were read. No author file was edited, no
compiler or numerical test was run, and no remote mutation occurred. Three
repo-restricted code queries and three immutable owned-source reads supplied
API evidence. The report write was interrupted once by a tool-runtime reset;
the exact input binding and completed review were retained in the conversation.

## Seven statements checked

1. **Row aggregate:** for fixed token `x`, endpoint multiplicity at most one
   makes `f↦f x` injective on options sending `x` into `R`. Its image lies in
   `R`, so there are at most `|R|` such options. Indicator expansion and sum
   interchange give the exact label-fiber-cardinality times `|R|` bound.
2. **Row credit:** `P.Nonempty` gives positive real pool cardinality. From
   `1/|P|≤β` obtain `1≤β|P|`, then multiply by the nonnegative raw count bound.
   This gives exactly `Σdamage≤|P|*(β*bound)`, without an extra normalization.
3. **Weighted column aggregate:** after swapping the two finite sums, each
   token contributes its nonnegative weight times an endpoint multiplicity
   at most one. The weight sign premise is present where needed.
4. **Unique preimage:** for a bijection on the complete finite token type,
   only `f.symm y` contributes. The equality is valid for signed weights too.
5. **Label grouping:** the explicit label-cover premise permits selecting
   each token's label in the outer finite sum. Extra labels have empty fibers.
   This is an identity and requires no weight sign assumption.
6. **Eligible column aggregate:** legality guarantees that every nonzero
   actual contribution has an eligible label. Replacing weights by zero on
   ineligible labels is therefore an equality. Apply the nonnegative weighted
   bound, then group labels; the eligibility condition remains on every term.
7. **Eligible column credit:** the grouped masked bound is nonnegative, so
   the positive-pool reciprocal argument yields the exact potential mean
   premise with factor `P.card`.

Empty sets and empty pools are covered by the non-credit statements. Both
credit statements explicitly require a nonempty pool. No independence
assumption or hidden sign assumption on `β` is used.

For H2, eligibility is `y∈A_k`; retaining the mask is necessary for later use
of H9 only on eligible labels. The source preserves that condition. These
are per-stage estimates: token-fiber identifications, increment caps, frozen
test semantics, and across-host AR/AC sums still require their own source
instantiations. Neither a schedule nor the H2 catalog theorem is established.

## Guards and API evidence

All seven root-qualified guards retain the exact filters, weight signs,
eligibility and label-cover conditions, reciprocal hypothesis, and nonempty
pool premise. Fourteen axiom outputs are requested but were not observed.

The reviewer independently fetched these sources at owned-repository commit
`3b6b263ff8e2e361638a5e5ba920cb7989d174dc`:

* `proofs/mo-206554.lean`, blob `e650fd492cbd6eb5069b968578da9eadce33656b`,
  confirms `Finset.card_le_one.mp` with two filtered elements.
* `proofs/mo-437709.lean`, blob `076068b563a3e925b1e227fab6d50345185494e6`,
  confirms `Finset.card_image_of_injOn` and the image-cardinality orientation.
* `proofs/mo-392522.lean`, blob `3bbe6ecc80f688ad564a05b5a9dc29ce9ca29fd0`,
  confirms `Finset.sum_eq_single_of_mem` and its callback shape.

After this source audit, actual compiler run `46356373035` for the separate
incidence family reported a mismatch between `Classical.propDecidable` and
`instDecidableAnd` when specializing its private indicator lemma. The frozen
matching source has two private indicator helpers with the same implicit
classical-decision design. In particular, a finite-set membership predicate
may synthesize a decision instance different from the helper's opaque
predicate. This is a concrete carryover risk from the same pinned runtime,
not an observed compiler failure of this matching source. The incidence
repair added `[DecidablePred predicate]` to preserve the caller's instance.
If this source produces the analogous diagnostic, apply that narrow repair
to its private indicator helpers while retaining every public guard.

The casts, indicator/filter rewrites, and reciprocal elaboration still need
the actual pinned compiler. The frozen matching source has not been changed
preemptively. Exact bytes, all guards, fourteen axiom outputs, diagnostics,
and exit code must be checked before reporting a kernel result; changes
require a new review binding.
