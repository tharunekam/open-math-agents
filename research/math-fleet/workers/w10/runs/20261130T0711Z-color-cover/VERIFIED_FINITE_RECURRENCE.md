# Verified finite color-cover recurrence

## Completed result

The complete finite minimum-cover recurrence is now proved and kernel-checked. For q ≥ 2, let h(q) be the literal minimum order of a finite triangle-free graph of exact chromatic number q. Let τ(F,q) be the least size of an independent family that, for every proper q-coloring and every designated apex color, contains all other colors in one of its members. The checked theorem proves

\[h(q+1)=1+\min_{\substack{F\text{ finite and triangle-free}\\\chi(F)=q}}\bigl(|V(F)|+\tau(F,q)\bigr).\]

Both minimum sets are proved nonempty. The proof constructs a finite independent cover before invoking attainment. Its upper direction builds the extension from an attained cover. Its lower direction decomposes an actual minimum graph, obtains its exact base chromatic number, transports the actual family, and counts originals, clones, and the apex.

The source also proves that every vertex decomposition of a minimum successor graph has minimum possible cover size for its own base: τ(F_a,q)=d(a). A separate exact weighted-budget equivalence turns a bound on the next literal graph minimum into an actual finite graph and cover fitting that budget, including weight zero. Independent vertex blowups preserve every admissible cover size and hence τ.

## Actual verification

[Successful run 46376778981](https://github.com/tharunekam/open-math-agents/actions/runs/46376778981) finished at 2026-11-30 08:03:27 UTC. It compiled all 33 source declarations and their 33 complete statement guards. The 14 newly selected pairs produced 28 actual axiom reports. Together with the unchanged, previously checked 19-theorem prefix, the cumulative chain contains 33 distinct checked helper theorems.

- Actual Lean exit: 0; no timeout.
- All 28 adapter contract tests passed.
- The exact source, guard, request, audit suffix, and assembled source were independently reconstructed and matched.
- All 16 original artifact-manifest entries were verified. All 17 text files from the actual artifact are preserved under evidence/46376778981-kernel-checked.
- All 28 named source/guard reports are complete, unique, and match both the compiler log and recorded axiom maps.
- Only propext, Classical.choice, and Quot.sound occur. No sorryAx or unapproved axiom occurs.
- The actual Lean 4.33.1 compiler and all nine pinned packages stayed unchanged before and after checking.

[Exact accepted source](https://github.com/tharunekam/open-math-agents/blob/a4632f4f9c7fa8b29d629724f37c6c2b3a7582f6/research/math-fleet/workers/w10/runs/20261130T0711Z-color-cover/ColorCoverCompleteRepair.lean) and [exact complete guards](https://github.com/tharunekam/open-math-agents/blob/2c59a4fa10b91bd1ea1755289364dd8df6ea67d2/research/math-fleet/workers/w10/runs/20261130T0711Z-color-cover/ColorCoverBlowupGuards.lean) are immutable. The opening source section preserves the historical 19-helper checkpoint comment verbatim; the later recurrence theorem is now proved and checked.

## Rejections and repairs

| Run | Actual outcome | Accepted additions |
|---|---|---:|
| 46372381553 | Rejected: neighborhood membership was changed unnecessarily into an adjacency goal. | 0 |
| 46374809334 | Rejected: a local minimum-set abbreviation was not explicitly unfolded. | 0 |
| 46376778981 | Accepted after both exact proof repairs and a fresh complete audit. | 14 |

The first repair deleted one 34-byte proof line. The second inserted eight bytes naming the local Orders definition in the simplification set. Neither changed a theorem statement or its independent guard. Both rejected evidence bundles remain recorded.

## Scope and continued work

This is a complete finite theorem in the helper namespace. Its literal order minimum agrees with the displayed defining set for the catalog h3, but this route does not compile an imported catalog wrapper. Official checking, catalog acceptance, and novelty flags remain false.

The uniform eventual upper budget in Erdős 1013 R2.H2 remains a separate obligation. The finite equivalence identifies its exact required construction: for every fixed positive weight, eventually produce one base and one cover whose combined excess, cover size, and apex fit the budget. A pointwise equivalence does not assert those eventual witnesses.

The next 14 source candidates and full guards are already prepared: isolated-component invariance, independent-set deletion, residual-order lower bounds, additive set-incidence restrictions, sharp original/clone degree bounds, and their excess formulations. Their compilation is the next action; they are not included in the checked count above.

The ordinary finite gadget investigation is complete for all one-vertex triangle-free extensions of C5. Its exact cover minima and explicit isomorphism certificates show no strict total-cost improvement in that family. The reproducible proof and computation are in gadgets/PENDANT_GADGETS.md. No general pendant obstruction is inferred from its finite searches.
