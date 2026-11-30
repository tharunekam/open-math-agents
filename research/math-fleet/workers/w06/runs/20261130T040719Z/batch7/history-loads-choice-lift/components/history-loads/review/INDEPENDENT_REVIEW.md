# Independent review: concrete H2 history-load accounting

**Verdict: source review PASS; kernel verdict pending.** The four mathematical statements, proof routes, literal guards, and exact dependency assembly are consistent. No source fix is requested. No author file was changed, and no compiler or mathematical test was run for this review.

## Exact executable evidence

| File | SHA256 |
|---|---|
| H2HistoryLoads.lean | `63ae723688266c8d6b02478a9fc9cfe74c0dc7f28481ece39f28fbfa1f749927` |
| H2HistoryLoads.append.lean | `aacfe429c76a6ee600314bd6bac63bc1269ac7270ca04fe442cfab59743ae322` |
| H2HistoryLoads.guard.lean | `ff0e8c0bc38ad9959c5256785a30349682fcfe8ec752a4e6a5b258da11d195a9` |
| declarations.json | `d911ecf6bfd80c5130203dcf5f323f52332f2cc8d7826db0d8eb7d7f806f2477` |
| FrozenTestHistory.lean | `79c6c34b347fc27795f32ed18d035457afb5dc22922a0551e3fcf64c93b1cedd` |

The flat source is exactly the frozen `FrozenTestHistory.lean` dependency, two newline bytes, and the new append. All four guard heads equal their original source heads after renaming the declaration. The new append contains no admitted theorem or new axiom declaration. These are source checks, not kernel acceptance.

## Mathematical and interface review

`current_history_is_frozen` uses the exact assigned-domain equivalence: a `some` value exists precisely at a host below the next host. Every entry outside that initial segment is therefore `none`. Restricting to that segment leaves the history unchanged, and every token at the next host is unassigned. The empty-history claim follows because neither branch can equal `some y`.

The row identity specializes the existing exact frozen cardinal increment with test set `D v ∩ A k`. Freshness prevents a chosen destination of guest `k` from already belonging to that guest's old used set. The finite sets are disjoint, so restricting their union adds cardinalities exactly. The pointwise restriction identities retain the strict condition `u < v`; updates at or beyond the test host have zero increment. Intersection rotation and a cast from natural numbers give the stated literal real-valued row formula.

The column identity uses the arbitrary real weight `if y ∈ A k then (w v k : ℝ) else 0`. The private mask calculation retains the conjunction of eligibility and chosen membership. The output also retains both outer conditions: `y ∈ D v` for the column itself, and `u < v ∧ y ∈ D v` for its increment. No sign assumption is needed for an exact weighted identity. It does not silently discard the eligibility needed by the later H9 credit bound.

The generic `Token` parameter directly admits the original H2 Sigma of omitted leaves. The accounting statements assume no completed schedule or averaged count. They do not need within-choice injection: they count destination sets. The separate pool-to-choice lift supplies injection and converts these chosen-set counts to the matching pool's local-token statistics. Its separate destination-membership field supplies the later zero increment when `y ∉ D u`.

## Source and compiler boundary

The private bridges compare concrete finite sets extensionally or compare optional assignments pointwise. This is the appropriate way to cross the observed canonical/classical decision-instance seams. No definite source/API defect was found. Rewriting the frozen identities and `exact_mod_cast` remain subject to the actual compiler; the dependency's clean source reports from a rejected module are not counted as independent accepted declarations here.
