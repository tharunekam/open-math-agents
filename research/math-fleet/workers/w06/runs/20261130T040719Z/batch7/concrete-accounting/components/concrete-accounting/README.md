# Concrete H2 accounting

This packet supplies the actual row and eligible weighted-column accounting functions for the H2 history construction. It contains four complete Lean proof attempts with literal guards. It has passed the deployed adapter's pure source-policy and byte-assembly checks; it has not been compiled. Independent review is requested against `SOURCE_FREEZE.json`.

## Stable interface

The namespace is `FleetH2Construction`. The test type is exactly

```lean
(Fin n × Set.Icc 2 n) ⊕ (Fin n × Fin n)
```

The six public definitions are:

| Definition | Meaning |
| --- | --- |
| `usedAt host label old v k` | Destinations assigned to label `k` by hosts strictly before test host `v`. |
| `chosenAt host label u choice k` | Destinations selected for label `k` at host `u`. |
| `load D A w host label old test` | Row loss in `D v ∩ A k`, or the eligible weighted column loss for `y ∈ D v`. |
| `allowance μ p D A w u test` | The exact frozen row or column credit summand, with coefficient `4 / (μ * p * n)`. |
| `credit μ p D A w t test` | The sum of those allowances over `u.val < t`; independent of the history. |
| `increment D A w host label u choice test` | The exact selected row or eligible weighted-column loss; zero unless `u < v`. |

All destinations and hosts have type `Fin n`; guest labels have type `Set.Icc 2 n`; weights are natural numbers. Token types are arbitrary. Neither token finiteness nor a completed schedule is assumed by these accounting identities.

## Four guarded declarations

1. **`initial_accounting`** proves that the constantly empty history has zero load, stage-zero credit is zero, and its exponential potential is exactly the number of tests. This statement requires no sign hypothesis on the potential scale, since every exponent is zero.
2. **`load_accounting_step`** proves the exact load recurrence after assigning the current host `⟨t, ht⟩`. Its hypotheses are the complete four-clause `ValidHistory` invariant and same-guest freshness of the chosen destinations against the old history. The domain clause implies that current-host tokens are still unassigned. The proof applies the literal row and column history-update results. The identity counts destination sets, so it does not silently replace set cardinality by token multiplicity.
3. **`credit_accounting_step`** proves the exact stage recurrence for every `t < n`. It applies the finite host-prefix step identity to the concrete allowance function.
4. **`credit_allowance_bounds`** proves all allowances nonnegative and every credit prefix between zero and `25 * p^2 * n / μ^2`. It retains the literal off-diagonal overlap bound, per-label total mass bound, incoming bound only for `y ∈ A k`, and degree bound only for `y ∈ D v`. Its numerical assumptions are `μ > 0`, `p > 0`, `n > 0`, `μ ≤ 1`, and `p ≤ 1/4`. The row prefix has the stronger checked constant 8, which is transferred to 25; the column prefix uses the exact constant 25.

All test-host comparisons remain strict. In particular, an assignment at `u = v` contributes no new loss or allowance to the frozen test at `v`. Credit bounds hold for every natural stage, including stages beyond `n`.

## Literal guards

The guards define their local functions by explicit `let` values for the frozen used set, chosen set, load, allowance, credit prefix, and increment. These are literal formulas, not freely supplied functions. The load guard expands every clause of `ValidHistory`, the assignment update is an explicit `if`, and the initial potential is the explicit exponential sum over the raw sum test type. There is no hidden assumption of a final assignment, a nonempty legal pool, or an H2 conclusion.

The assignment equality is proved pointwise in the guard before transport. Private source equalities also transport finite-set cardinalities and eligible weighted sums between the generic credit-prefix API and the fixed `Fin n` formulas, rather than requiring different decision instances to be definitionally equal.

## Reproducible dependency assembly

`build_bundle.py` pins each dependency's original SHA256 and joins the components in the following order, separating adjacent components by exactly two newline bytes:

1. `ConcreteHistorySchedule.lean`, which already contains the checked potential source, the host-history source, and the concrete history-schedule append.
2. Checked `H2LoadBudget.lean`, removing only its duplicate leading `import Mathlib` line.
3. The repaired `H2TestBudget.append.lean` at `f25970e1…`.
4. The accepted `FrozenTestHistory.append.lean`.
5. `H2HistoryLoads.append.lean` at `aacfe429…`.
6. Checked `H2CreditTotals.lean`, removing only its duplicate leading `import Mathlib` line.
7. The independently reviewed `FrozenCreditPrefixes.append.lean`.
8. This packet's `H2ConcreteAccounting.append.lean`.

No dependency proof is changed. Some components have actual accepted compiler evidence, while the repaired test-budget source and newer history/prefix components still require their own complete acceptance. `SOURCE_FREEZE.json` records that distinction rather than attributing the status of an older dependency to this packet.

`build_guards.py` reproduces the four literal guards and declaration map. The `verifier-input` directory preserves the full source, guard, declaration map, adapter-generated assembly, and eight paired axiom-print commands. Only `assembled_bytes` from the deployed verifier is called locally; no Lean process, remote dispatch, repository mutation, or compiler-result finalization is performed by these scripts.

## Remaining construction boundary

This packet eliminates the accounting premise once the final construction supplies its local chosen assignments. Availability still requires the legal matching pool, small-increment bounds, unnormalized mean bounds, and local choice validity. The token model and source H2 data must also be instantiated in the final construction. These accounting results do not claim H2 closure.
