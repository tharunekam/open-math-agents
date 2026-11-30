# Matching pools to concrete H2 history choices

Status: **UNCOMPILED**. Nine complete attempted theorem proofs and nine named original-statement guards are included. No complete H2 schedule or target closure is claimed. There were no compiler runs or mathematical tests for this packet.

`liftChoice host u D f t` is `some (f ⟨t,h⟩).val` when `h : host t = u`, and `none` otherwise. Its exact `some` characterization pins this definition's operational meaning. Evaluation on local tokens proves that the lift is injective as a function of the matching.

The image of any finite local matching pool therefore has the same cardinality, is nonempty exactly when the original pool is nonempty, and preserves every real finite test sum. Each lifted choice has exact current-host domain, a separate `y ∈ D` guarantee, injection on assigned tokens, and the original allowed/unused guarantees whenever its matching has them.

Two identities supply the history-accounting interface:

- For arbitrary destination set `R`, the cardinality of the chosen destinations of guest `k` inside `R` is exactly the number of local tokens with label `k` whose matching image lies in `R`. Use `R = D v ∩ A k` for the row increment; finite-set intersection commutativity then gives the literal row order in `H2HistoryLoads`.
- For arbitrary real label weight and an eligibility predicate, the eligible chosen-destination sum at a fixed `y` equals the corresponding local-token sum. The only eligibility premise is that every local token actually sent to `y` has an eligible label. Use `weight k = (w v k : ℝ)` and `eligible k = y ∈ A k`; the matching's allowed-image property supplies this premise. No weight sign or independence premise is required. The proof includes the case `y ∉ D`, where both sums are zero.

`h2_lift_pool_operations` specializes these operations to the exact original domain

```lean
Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}
```

with actual host fiber `{t // host t.1 t.2 = u}` and destination subtype `{y : Fin n // y ∈ D u}`. Its only pool hypothesis is per-member allowed/unused legality. It assumes no schedule, completed embedding, averaged counts, balance, or unproved availability. The separate local-host-pool theorem supplies such a pool when its hypotheses hold.

The flat source preserves `continuation/h2-history/HostHistory.lean` byte for byte, then appends the new source after exactly two newline bytes. All nine guard heads are identical to their source heads after replacing the declaration name and qualifying `liftChoice`; the constructor/definition behavior is independently explicit in the `some` and chosen-membership equivalences. Each source/guard pair has an axiom print in the raw guard.

`SOURCE_FREEZE.json` binds the original H2 commit/blob/hash, exact dependency and executable bytes, declarations, and guard-head comparison. `API_SOURCES.json` records the selected-repository `Finset.sum_image` example. Dependent-if reduction, finite image/cardinality APIs, `Finset.card_bij`, single-term sums, and the final dependent-domain specialization still require the actual compiler.

## Actual round-6 elaboration repair

Run `46369328699` reported only a deterministic `whnf` timeout at the large actual-domain `h2_lift_pool_operations` declaration, at the default 200,000-heartbeat limit. The eight other source/guard pairs were clean inside the rejected whole module; they are not counted here as an accepted family. This repair adds only `set_option maxHeartbeats 800000 in` scoped to that one declaration, a finite fourfold limit. The proof body, every public head, every raw guard byte and the declaration map are unchanged. No theorem failure is bypassed and no unlimited resource option is used. This revised source awaits the actual rerun.
