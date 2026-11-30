# Frozen-test history extension

## Status and scope

This packet contains four complete Lean proof attempts for the exact chronology
of H2 row and column tests. It is a separate append to the existing
`FleetHostHistory` source. No existing source or guard bytes were edited.

**Kernel status: UNCOMPILED.** The local helper adapter accepted the source and
literal guards and generated eight expected source/guard axiom commands. This
was a pure source-policy and byte-assembly operation, with no compiler or
remote action. Independent source/mathematical review has been requested from
the controller. The actual third compiler batch produced clean reports for all five base
HostHistory source declarations, but its combined module failed in two base
guards. Root repaired those guards; their rerun remains pending. Revision 2
of this extension removes only the two proof-local `classical` commands from
its row/column guards to preserve the supplied decision instances. The full
source and all four guard statement headers are unchanged.

All inputs are current-workspace artifacts for `tharunekam/open-math-agents`.
No additional repository, private source, or external API was accessed to
author this extension. The existing H2 source and ordinary proof remain the
application target; this packet proves neither that a complete schedule exists
nor the parent H2 conclusion.

### Revision 3: explicit transport after actual guard diagnostics

Actual run `46363804420` produced clean axiom reports for all four source
theorems, but rejected all four literal guards. Merely removing proof-local
classical commands did not resolve the underlying decision-instance issue.
The first two repaired guard proofs now apply function extensionality and
`congrFun`, then explicitly split the relevant comparisons. The row guard
uses pointwise history equalities and finite-set membership/cardinality
transport. The column guard transports membership indicators pointwise
before summing. Both final load transports split `u < v` explicitly.

All source bytes and all four literal statement headers are unchanged. The
actual-artifact diff and evidence are in `REPAIR_FROM_46363804420.{diff,json}`.
The revised guards require independent review and an actual rerun; no new
accepted-helper result is claimed by this repair.

## Files and dependency order

1. The byte-exact base is
   `session-local/continuation/h2-history/HostHistory.lean`,
   SHA256 `1d2d8b8bd4a46bba0700479a36005a1439f2e8a9f63b50debf3e1170ab588817`.
2. `FrozenTestHistory.append.lean` introduces `FleetFrozenTests.restrictBefore`
   and the four new theorem attempts. It imports nothing and is intended to
   follow the base source.
3. `FrozenTestHistory.lean` is exactly the base bytes, one newline, and the
   append bytes. The base contributes its existing `import Mathlib`.
4. `FrozenTestHistory.guard.lean` states all four conclusions with every
   `restrictBefore`, `assignHost`, `usedDestinations`, and
   `chosenDestinations` occurrence expanded to its literal function, filter,
   or conditional expression. It has no imports and no print commands.
5. `declarations.json` names only the four new public theorem/guard pairs.
   `verifier-input/` contains byte-identical source, guard, and declaration
   copies plus the pure adapter's assembled source and axiom commands.

The base declarations reused by the append are
`FleetHostHistory.restricted_card_increment`,
`FleetHostHistory.used_destinations_after_step`, and
`FleetHostHistory.used_and_chosen_disjoint`. No new Mathlib API lookup was
needed. The additional proof steps use function extensionality, case splits,
the standard finite-sum addition identity, and disjoint finite-set membership.

If the base source needs a compiler repair, preserve the frozen append and
guards and deliberately regenerate the full source against the repaired base.
The full-source hash is tied to the exact base above.

| File | Bytes | SHA256 |
| --- | ---: | --- |
| `FrozenTestHistory.append.lean` | 5899 | `c4e35cf91c44e4788ce5c056f97998414c4b43833a5cdba25c31a571d915a3bf` |
| `FrozenTestHistory.lean` | 13576 | `79c6c34b347fc27795f32ed18d035457afb5dc22922a0551e3fcf64c93b1cedd` |
| `FrozenTestHistory.guard.lean` | 9464 | `deeabeb84518a2d2aafb3d00c5901fe39fabff3a5b365b239a769bd10ce7fde3` |
| `declarations.json` | 603 | `6adfbfda73561c2e325e698ea56ca41913db20ed5dcccee5650ba16e8da18414` |
| `verifier-input/assembled.lean` | 23636 | `a9374bf69c01467c12dad9c4e85543271a96ee2ffafe67faa8ee27ee271359ae` |
| `verifier-input/axiom-commands.lean` | 592 | `80f9c965979e0a5205ddf082dba1ebd2049bf873adf3b61c7b94085b840f89ee` |

`SOURCE_FREEZE.json` binds all of these files and the base prefix. Its SHA256 is
`b4ebdee9cc6d1e57b9d5333cda80001ab593e2b40354cb9e258b1f20e371386b`.

## Exact meaning

Let `host : Token → Host`, with `Host` linearly ordered. A partial history
assigns an optional destination to each token. The new definition is

```lean
restrictBefore host v history x :=
  if host x < v then history x else none
```

Thus a test attached to host `v` sees only assignments from hosts strictly
before `v`. The restriction is applied to the actual partial history, so it
does not require a separate claim that the history already has a particular
assigned domain.

For a guest label `k`, write `U_v(old,k)` for its used-destination set in this
restricted history and `C_u(choice,k)` for the destinations chosen at host
`u`. These are the existing base definitions, with restriction inserted into
the history argument. The sets count distinct destinations.

### 1. `restrict_before_unchanged_of_not_lt`

For `¬ u < v`,

```lean
restrictBefore host v (assignHost host u old choice) =
  restrictBefore host v old
```

For each token below `v`, its host cannot equal `u`, so assignment at `u`
leaves its old value in place. Every other token is suppressed by the
restriction on both sides. This requires no freshness, assignment-domain, or
legality assumptions. In particular, `u = v` belongs to this unchanged case.

### 2. `restrict_before_assign_of_lt`

For `u < v`,

```lean
restrictBefore host v (assignHost host u old choice) =
  assignHost host u (restrictBefore host v old) choice
```

A token at `u` is below the threshold and receives the chosen value on both
sides. A token at any other host keeps precisely its restricted old value.
The proof separates these two cases by function extensionality.

### 3. `frozen_row_card_increment`

Assume every old token at host `u` is unassigned and that no newly chosen
destination at `u` coincides with an old destination of the same guest. Then
for every guest `k` and finite destination set `R`,

\[
|U_v(\operatorname{assignHost}(u,old,choice),k)\cap R|
=|U_v(old,k)\cap R|
+\begin{cases}
|C_u(choice,k)\cap R|,&u<v,\\
0,&\neg(u<v).
\end{cases}
\]

In the active case, the second restriction theorem reduces the result to the
base `restricted_card_increment`. The unassigned condition survives
restriction because restricting `none` returns `none`. Freshness against the
full old history implies freshness against its restriction: a `some y` value
in the restricted history is the same `some y` in the old history. A private
lemma makes that implication explicit. In the inactive case, the first
restriction theorem makes both loads identical.

The unassigned premise is retained: assigning a previously assigned host
could remove old destinations and would not in general give an additive
cardinality formula.

### 4. `frozen_column_weight_increment`

For a finite set of guest labels `K`, any real weight function `weight`, and
any destination `y`, under the same unassigned and same-guest freshness
premises,

\[
\begin{aligned}
&\sum_{k\in K} weight(k)
  \mathbf 1_{y\in U_v(\operatorname{assignHost}(u,old,choice),k)}\\
&\quad=\sum_{k\in K} weight(k)\mathbf 1_{y\in U_v(old,k)}
+\begin{cases}
\sum_{k\in K}weight(k)\mathbf 1_{y\in C_u(choice,k)},&u<v,\\
0,&\neg(u<v).
\end{cases}
\end{aligned}
\]

For each guest, the base union theorem gives the new used set, and full-old
freshness gives disjoint old and chosen sets after restriction. Consequently
the union membership indicator is the sum of the two membership indicators.
The proof establishes this by membership case splits and then distributes
the finite sum. Multiplication by a real weight preserves an equality, so no
weight-sign premise is needed. The inactive case is again immediate from the
unchanged-history theorem.

## H2 application boundary

Use the existing omitted-leaf tokens, their guest label, and their host as the
three generic data maps. A test attached to host `v` has a fixed guest/target
set or a fixed target destination throughout its lifetime. Setting `R = D_v`
in the row identity yields the chronological row update. The column identity
uses the desired fixed weights at `v`, for example a weight with the literal
eligibility mask `if y ∈ A_k then weight_v(k) else 0`. The theorem accepts
that entire weight function; it neither drops the mask nor invokes H9 for an
ineligible guest.

Only hosts `u < v` increment these restricted test loads. Assignments at
`u = v` and later hosts may continue to enlarge the full used-destination
history, but their contribution to a test at `v` is exactly zero. This is the
freeze needed when connecting the concrete schedule to the finite potential
argument and the matching-pool mean bounds.

The formulas alone count destination sets. To identify the chosen-set
cardinality or indicator with the corresponding token-incidence damage,
reuse the actual host matching's injectivity. The generic identities remain
valid even if several new tokens choose the same destination, because that
destination is counted once. No local matching existence, global scheduling
induction, load-budget bound, or final embedding is supplied as an assumption
hidden inside this packet.

Empty guest sets, empty destination sets, empty test sets, and arbitrary real
weights satisfy the same identities. No exceptional case is excluded by an
unnecessary positivity or nonemptiness premise.
