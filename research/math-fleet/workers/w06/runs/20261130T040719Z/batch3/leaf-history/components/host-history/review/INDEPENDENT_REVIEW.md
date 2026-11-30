# Independent review: concrete host-history updates

**Mathematical and literal-guard review: PASS. Source review: PASS after the coordinated API-name repair. Kernel status: UNCOMPILED.**

The frozen source is `HostHistory.lean`, 7676 bytes, SHA256 `1d2d8b8bd4a46bba0700479a36005a1439f2e8a9f63b50debf3e1170ab588817`. The guard remains `c140756ba9735aaccef9dc8b33f70b86395d2ff788046dcff769d7ba680fcd7a`, and the declaration map remains `b7f9aade977cd17bef509a6b18f3ee3311ba0b73b4b8d70252a735444f0bd8f8`. All five public statements and their literal guard statements are unchanged by the repair.

## Five mathematical statements

The assigned-domain theorem correctly says that a token is assigned after the step exactly when its host was already done or is the current host. Current-host completeness is supplied by the explicit choice hypothesis. Values of choice outside the current host are ignored by the actual update.

The legality and injectivity theorem preserves three distinct invariants. Admissibility follows from the appropriate old or current assignment. For same-guest collisions, two current assignments use local-choice injectivity, two old assignments use the old guest invariant, and each mixed case uses freshness with the correct label-equality orientation. For same-host collisions, equality of the hosts forces both tokens into the current branch or both into the old branch; local-choice or old-host injectivity then applies. No global injectivity across different guests at different hosts is assumed.

The exact used-destination union theorem includes the necessary hypothesis that old assignments at the current host are none. This prevents an old used destination from disappearing when the current host is overwritten. The forward direction separates an updated witness according to its host; the reverse old-witness direction uses none != some y to rule out the current host. Chosen witnesses are installed directly. No token or destination is replaced by a cardinality-only surrogate.

The disjointness theorem takes a hypothetical destination in both sets, extracts its new and old token witnesses, obtains their equal guest labels from the common guest k, and invokes freshness. It needs no completeness assumption on the local choice.

Finally, intersecting the exact union with R distributes over the union, the disjointness restricts to both intersections, and cardinality of a disjoint finite union gives the exact additive increment. There is no unjustified natural-number subtraction or implicit monotonicity assumption.

## Applicability and scope

The history is an actual partial function from tokens to optional destinations. The three data definitions compute the current-host update, the destinations already used by a guest, and the destinations newly chosen at this host. The five theorems preserve or measure these actual objects. No successful global schedule is an input.

The empty-token, empty-host-fiber, and empty-destination cases are valid under the stated conditional hypotheses. The token type need not be finite for these set identities; finiteness of the destination type suffices for the used-destination finsets. The host-update identity itself does not require an ordering, since the caller supplies its completed-host predicate.

The restricted increment counts distinct new destinations. To identify that number with the row token-count increment used in the matching-pool bound, the application must also use the local-choice injectivity already available from a matching. Similarly, the frozen test loads after their own host are not automatically the full growing used-destination intersections: the existing chronological freeze condition must remain separate. The source makes neither of those identifications silently.

## Guard fidelity

All five guards state the update as its literal if-expression and expand both used/chosen sets into their finite-universe filters with the exact existential token witnesses. Thus all three helper definitions are checked through their actual meanings. Every old legality/injectivity hypothesis, current-choice condition, freshness hypothesis and current-host-unassigned condition is retained. The statements do not add the desired invariant or a successful-schedule premise.

## Decisive API check and repair

The original final proof used `Finset.union_inter_distrib`. A bounded same-repository lookup found repeated exact-shape uses of `Finset.union_inter_distrib_right` for `(A union B) intersect R`, together with the same `Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left` pattern and `Finset.card_union_of_disjoint`.

The API example is `proofs/oeis-a124526.lean` at commit `bd52a2fbaba43da1b990159816cfa1637ca36f15` in `tharunekam/open-math-agents`, Git blob `9097a9256415a198756d5d629d9af2ccbad7e4fe`. Root applied the reviewed spelling. Reversing that one six-byte suffix addition reproduces the exact old source SHA256 `820154304251f99f86a7af3eee8067393a0fbd059d798109dc88782984d196ce`, confirming that no other source byte changed. The reviewer made no author-file edit.

The source-policy and deterministic-assembly functions of the deployed adapter accept the repaired source and unchanged guard, which already contains no print commands. Ten named axiom requests are generated. The JSON companion binds their assembled and audit hashes. This is not a Lean result: actual compilation, five declaration checks, all ten permitted axiom outputs and successful exit status remain required. No numerical test, remote mutation, or external-repository access was performed by this reviewer.
