# Actual H2 optional-pool availability

**Complete attempted proof; UNCOMPILED.** One public theorem and one expanded original-statement guard are frozen for independent review. No compiler, mathematical test, remote write, or full H2 claim was made for this packet.

`FleetH2OptionalPool.exists_optional_pool` uses the actual global domain

```lean
Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}
```

and the source's exact `Nat.card` host/guest weights. Its structural and numerical hypotheses are those of the local-host-pool theorem, plus the displayed nonnegativity of `W = d*n/log n`. The only additional history input says that every old assignment belongs to its guest's supplied used set. It assumes neither a complete schedule nor legal/injective old history.

The conclusion supplies a finite pool `Q` of optional global assignments, of cardinality `ceil(μ*(pn/2)/2)` and nonempty. Every choice assigns exactly the current host's tokens, is `none` elsewhere, lies in the actual `D(host t) ∩ A(label t)`, is injective on assigned tokens, and is fresh against every old assignment of the same guest. It also proves, for every literal row/column test, that each concrete accountant increment lies in `[0,W]` and that its finite pool sum is at most `Q.card * allowance`.

## Proof composition

The local-host theorem supplies a sparse pool `P` of bijections on the actual host fiber. The previously frozen lift takes its exact image as `Q`, preserving cardinality, nonemptiness and every real test sum. Local allowed/unused legality yields the optional-choice properties. A hypothetical collision with old supplies used-set membership through `holdused`, contradicting the local matching's unused condition.

Three private transports compare the concrete accountant's chosen sets with the history definition, rotate the row intersection, and convert eligible chosen-column sums to local-token sums. They use the frozen lift's exact cardinality and weighted identities. Finite sets are transported extensionally, and conditional real sums are transported pointwise to handle the concrete decision-instance seams observed in actual runs.

The two actual-domain statistics theorems supply each local-token increment bound and pool mean. Case analysis retains all masks: rows are active only when `u < v`; columns require `u < v` and `y ∈ D v`; the column allowance also retains `y ∈ D u`. The eligible product `w(v,k)*w(u,k)` is preserved inside the column credit. Inactive increments are zero, using the stated `W ≥ 0` for their upper bound. No H7/H8/H9 total-credit assumption or potential bound is needed by this availability theorem.

## Guards and dependency boundary

The public theorem spells out the literal row-product plus column-product test type. Its guard expands all three occurrences of `increment`, the occurrence of `allowance`, and their chosen finite sets. The original leaf domain, first six source assumptions, `Nat.card` weights, loss bounds and history membership premise are unchanged.

`ASSEMBLY.json` records every selected component range, original and selected SHA256, and output byte range. Shared parameter/token proofs already occur in the local-host bundle and are not duplicated from the statistics flat file. Only two leading duplicate import lines are removed. The exact `Test` abbreviation is selected separately, so no unrelated test-budget theorem becomes a dependency. Full standalone component references are listed separately. All included proof bytes are preserved.

The local-host and matching-lift dependencies contain the independently reviewed repairs for run `46369328699` and await their rerun. The matching lift and actual statistics are independently source-reviewed, but also await compilation. This composite theorem remains uncompiled even if any dependency later passes. The next step is the guarded compiler check, followed by the root's finite-history and asymptotic H2 assembly.

## Dependency rebind after run 46369328699

The public optional-pool append, expanded guard, declaration map and exact statement prototype are byte-identical to the independent source-review PASS. Only the reviewed local-host, matching-lift and local-statistics dependency revisions replace their earlier selected bytes. `DEPENDENCY_REBIND_46369328699.json` records every old/new source and selected-range hash, the frozen proof review and all three repair reviews. The standalone source remains uncompiled; this rebind does not claim acceptance from clean declarations inside earlier rejected modules.
