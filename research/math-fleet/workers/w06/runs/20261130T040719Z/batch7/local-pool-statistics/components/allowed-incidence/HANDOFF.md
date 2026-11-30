# Exact allowed-incidence counts on the H2 domains

## Status

This packet contains six complete attempted Lean proofs and six literal guards, requesting twelve paired axiom reports. **The new packet is uncompiled.** It has been sent for independent source review. No compiler, numerical test, remote write, or workflow mutation was performed by the author. The packet proves counting identities conditional on the displayed finite data; it neither assumes averaged counts nor asserts a global matching schedule or the full H2 conclusion.

`AllowedIncidenceCounts.append.lean` is the new code. The flat `AllowedIncidenceCounts.lean` is the exact repaired token source, two newline separators, and the exact new append. `DEPENDENCIES.json` binds that dependency to SHA256 `262118ffcdb4414e9eb4628738221decd052f0785e527339176e687642dba3c1`. Its earlier source failed actual run `46360777107` because three guest binders needed explicit `Set.Icc 2 n` annotations; the revised source is awaiting a clean rerun at this assembly snapshot. This counting packet does not claim acceptance from that repaired dependency.

The public namespace is `FleetAllowedIncidence`. `declarations.json` names each theorem and corresponding `FleetAllowedIncidenceGuard` guard. Every guard repeats the complete public statement literally after the theorem name.

## Six results

For generic finite tokens X with label:X to K, a destination finset D, and allowed sets A(k), the right-side type is exactly `{y : V // y in D}`. The initial relation is y.val in A(label(x)); the residual relation also requires y.val not in used(label(x)).

1. `row_card_eq_intersection` identifies each original row cardinality with `card(D intersect A(label(x)))`.
2. `codegree_card_eq_intersection` identifies every ordered row-pair codegree with `card(D intersect A(label(x)) intersect A(label(x')))`. This is an identity for all pairs, including the diagonal and equal labels. A subsequent different-label bound may be applied only in its original conditional case.
3. `column_card_eq_sum_label_fibers` identifies a column's real cardinality with the sum over labels of the exact real fiber cardinality, masked by y.val in A(k). It does not omit eligibility or substitute an arbitrary weight.
4. `lost_row_card_eq_intersection` expands the literal lost-edge predicate `allowed AND NOT (allowed AND unused)`. Its cardinality is exactly `card(D intersect A(label(x)) intersect used(label(x)))`.
5. `lost_column_card_eq_sum_label_fibers` gives the corresponding real weighted fiber sum. A label contributes only under the conjunction y.val in A(k) AND y.val in used(k). Thus the eligibility condition needed by H9 remains present when the load is related to the history.
6. `h2_host_fiber_counts_and_positive` instantiates the fiber cardinalities on the original H2 omitted-leaf tokens at a fixed host. It proves equality with the source's exact `Nat.card` weight and proves positive weight for the label of each actual token.

The first, second, and fourth identities use a direct finite bijection from the filtered destination subtype to the corresponding filtered D. The third and fifth partition the finite token set by its actual label, using natural indicator sums before casting to real numbers. The last result calls the previously authored `h2_token_fibers`; it does not create an independent positivity assumption.

## Exact source-facing instantiation

The immutable target is `OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H1_R1.H2` in selected repository `tharunekam/open-math-agents`, commit `528f38f78a24a16b211dc1bb4b27fe3e1b376221`, path `reductions/Erdos743.erdos_743.variants.almost_linear_degree.R2.H1.R1.lean`, Git blob `66668b714da69477fcc672afcba8906d04f32be6`, SHA256 `c48dd0360c7c6aa379fc0ce1ba091437ce5b97e0afbf563721346a3229f00328`. Its guest type is `Set.Icc 2 n`, and the leaf type of guest k is `{v : Fin k // v notin C k}`.

At host u, take

    X = {t : (Sigma k : Set.Icc 2 n, {v : Fin k // v notin C k})
         // host t.1 t.2 = u}
    label(t) = t.val.1
    Y = {y : Fin n // y in D(u)}.

The generic fiber `card(univ filtered by label(t)=k)` is exactly

    w(u,k) = Nat.card {x : {v : Fin k // v notin C k} // host k x = u},

by the sixth theorem. This retains the original leaf and its original guest; no replacement by `Fin(w(u,k))` is used. Every guest binder in the source-specific corollary is explicitly typed, including those that precede a `Fin k` expression.

For an actual token t at u, the positive clause gives `0 < w(u,label(t))`. Therefore the target's conditional H4 may be applied to that guest, and rewriting with `row_card_eq_intersection` transports its `near` estimate to the actual row count. For two actual tokens with distinct labels, the same clause supplies both positive-weight premises of H6; `codegree_card_eq_intersection` then transports that estimate to their codegree. No H4 or H6 estimate is asserted for an empty or zero-weight guest fiber.

For y:Y, its subtype property supplies y.val in D(u), exactly the premise of H5. `column_card_eq_sum_label_fibers` and the sixth theorem replace the actual column count by the H5 sum over the original weights. H1 supplies total-token/destination balance through the earlier token total-count theorem, and H3 supplies the label-fiber cap through the sixth theorem. These are source maps to the already authored residual-pool theorem; no additional degree assumption beyond the target's original conditions is introduced.

## History and remaining local interface

The `used` argument is a finset-valued function of the guest, matching the parent's `FleetHostHistory.usedDestinations` representation. The counting results hold for every such function and do not assume that a legal history exists. The actual history invariant will identify that finset with previously chosen destinations.

The row's lost intersection is a subset of `D(u) intersect used(k)`, so its bound follows from the frozen row load. The column identity is the exact eligibility-masked used-fiber sum that must be bounded by the frozen column load. The separate history, matching-damage, credit, and potential families establish those temporal facts; this packet only supplies their exact incidence counts.

Together with the reviewed residual-pool composition, these identities make the local H2 graph interface concrete. Still required are the final Lean instantiation of all original near/count hypotheses, the formal load bounds from the legal history, the global finite schedule induction, and reconstruction of the final embeddings. No exact target closure is claimed.

## Compiler obligations

Each reusable predicate-count helper explicitly takes `DecidablePred`, addressing the actual decision-instance failure mode seen in previous compiler runs. The finite subtype bijection uses `Finset.card_bij`; the label partition uses `Finset.sum_eq_single_of_mem`; real column identities use exact natural-to-real casts. The H2 corollary uses the token-family APIs and the same `Nat.card_eq_fintype_card` / `Fintype.card_subtype` conversion used there. Actual elaboration of these interfaces and all six guards remains pending. A successful run must produce twelve paired axiom reports without `sorryAx`.

## Dependency refresh after run 46363804420

The six counting proofs and all literal guards are unchanged. The flat source now contains the token-family repair for concrete predicate/intersection decision instances. Original bytes are archived under `before-run-46363804420/`. This deterministic prefix refresh does not establish compilation of either dependency or new counting statements.

## Actual compiler repair after run 46365944251

The previous eight-declaration local-pool module was rejected. Three diagnostics were in these row/codegree/lost-row identities: `rw [subtype_filter_card]` did not match the instantiated subtype filters. The three proof bodies now give their direct `Finset.card_bij` maps, using subtype value and literal intersection membership in both directions. All six public theorem heads, all six guard bytes, and the declaration map are unchanged. This repaired revision has not been compiled. The token dependency is unchanged and had clean source reports in the rejected module; no partial module acceptance is claimed. Exact prior bytes, proof-only diff, and diagnostic bindings are archived in this directory.
