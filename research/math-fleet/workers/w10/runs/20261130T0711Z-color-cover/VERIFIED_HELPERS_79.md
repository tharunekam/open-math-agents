# Seventy-nine verified color-cover helper statements

## Completed formal checkpoint

There are now 79 distinct Lean helper theorems with 79 separately restated full statement guards. Every addition has passed the canonical hosted compiler, and both the root worker and an independent reviewer have audited the actual raw artifact. The accepted count is the union of theorem names across the successful batches below; guard reports are not counted as additional mathematical statements.

| Successful run | Newly accepted pairs | Total distinct pairs | Request commit |
|---|---:|---:|---|
| 46383885139 | 21, after the earlier accepted 33 | 54 | dfe5a624d34189b99b7e46f9a1c1e0402154f66d |
| 46396603621 | 6 | 60 | b331d06a4b7cc969bba5c16ebff681c9ff5dde1d |
| 46403830136 | 8 | 68 | 681981755ce8b4a4951979515d7d07fadf1f75dd |
| 46404855481 | 11 | 79 | 63c23f97db1072a82974ac9a9ae77903b83acc15 |

Each successful batch has compiler exit code zero, no timeout, exactly the selected source and guard axiom reports, and no axioms beyond propext, Classical.choice, and Quot.sound. The actual verifier jobs each ran 28 passing verifier tests. Every rejected whole batch contributes zero accepted additions, even where individual reports were clean. The rejected artifacts and exact repair diffs are retained.

The mathematical runtime remains pinned to formal-conjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474, and Lean v4.33.1 / commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Both audits check all nine package revisions, the manifest, Lake, the installer script, and identical before/after environment bytes within each run. The later runs record elan manager 4.5.0, while an earlier run recorded 4.4.0; this unpinned manager version is explicitly recorded rather than confused with a compiler revision change.

## Meaning of a cover

For a graph G and palette q, an independent family I_j covers G when, for every proper q-coloring c and every proposed apex color a, some I_j contains every color other than a. The clone-and-apex extension retains G, adds a clone adjacent exactly to each I_j, and adds an apex adjacent to every clone.

The cover condition is equivalent to failure of q-colorability of this literal extension. Independent family members preserve triangle-freeness, and a positive finite palette on the base gives a coloring with one extra color on the extension. The helper development proves the actual equivalence, the finite existence and attainment facts, and the resulting exact recurrence for finite triangle-free chromatic minima.

Write h(q) for the literal least order of a finite triangle-free graph of chromatic number exactly q, and tau(G,q) for the minimum cover cardinality with the stated independent-family requirement. These are literal minima over actual graphs and actual covers; no desired coloring is assumed as a premise.

## The six certificate and homomorphism additions

The certificate theorems justify two exact lower-bound methods.

* Exclusive actual coloring/apex requirements force distinct cover members when their possible independent containers are exclusive.
* Nonnegative integer weights on actual requirements, together with a capacity bound for every possible independent container, give total requirement weight at most cover cardinality times capacity. All arithmetic is integral; zero endpoints are allowed. The minimum-cardinality variants explicitly supply an attained cover family.

The homomorphism theorems say that if every distinct pair in a graph is adjacent or joined by a three-edge walk, every adjacency-preserving map into a triangle-free simple graph is injective. The finite cardinal consequence follows. These general statements are Lean-verified; the JSON certificates for particular finite graphs remain separately checked ordinary finite proofs.

Accepted source: ColorCoverCertificates.lean.
Full guard: ColorCoverCertificatesGuards.lean.
Raw evidence: evidence/46396603621-kernel-checked/.

## The eight partial-clone additions

Two statements give exact order barriers from an independent deleted set and an actual cover. In particular, the appropriate cardinal shape gives h(q) <= 2r+b; with an explicit exact-q input graph and the stated order/partition equalities, it yields 3h(q)+b+2 <= 2M for the actual output order M.

The remaining six statements complete the palette-three partial-clone criterion and construction properties. For an exact-three-chromatic base, independent S, and independent T consisting of vertices outside S with no neighbor in S, the literal partial-clone graph is three-colorable exactly when the complement of S admits a two-coloring that is constantly zero on T. Thus failure of that precise constrained two-coloring gives chromatic number four. The actual construction's successor color bound and triangle-free preservation are proved separately with their full hypotheses.

The final successful repair changed only one proof site: the natural cast in the Mathlib chromatic-number equivalence was normalized in a typed local equivalence before rewriting. All mathematical statements and full guards remained unchanged.

Accepted source: ColorCoverThreeCastRepair.lean.
Full guard: ColorCoverThreeCompleteGuards.lean.
Raw evidence: evidence/46403830136-kernel-checked/.

## The eleven class and ratio-barrier additions

A p-colorable deleted set can replace a single independent set in the coloring argument. The proofs glue the actual colors on a set and its complement, extract the residual literal chromatic minimum, and construct a coloring from a covering family of independent classes even when those classes overlap.

The finite construction gives h(q+1) <= 2h(q)+1 for positive q, and its iterated form h(q+t)+1 <= 2^t(h(q)+1). These are proved using actual finite graphs.

For q=p+k with p,k positive, an actual independent cover, an explicit exact-q input graph, and the precise order/partition shape in the guards, the final construction-specific inequality is

    (2^p+1)h(q) + 2^(p-1)(b+1) + 1 <= 2^p M.

If that output also satisfies w M <= (w+1)h(q), then w < 2^p. The generic integer lemma includes its zero endpoints. This is a restriction on the specified construction shape, not a global lower bound for h(q+1)/h(q). In particular, improving the target accuracy within this shape requires enough independent classes; these results do not refute the parent asymptotic conjecture.

The final successful repair adds only the explicit associativity equality needed by an arithmetic normalization step. All 65 statements in that full source and its guards are unchanged.

Accepted source: ColorCoverClassBarrierRepair.lean.
Full guard: ColorCoverClassBarrierGuards.lean.
Raw evidence: evidence/46404855481-kernel-checked/.

## Completed finite problems and current next step

The independently checked fixed-base cover minima include the chain with extension orders 45, 44, 43, and 42; four additional 26-vertex bases; and all three pair bridges among the added vertices 22, 23, and 24. All three pair bridges have exact cover minimum 16 and therefore require 43 vertices for a six-chromatic clone-and-apex extension on that fixed base. They do not improve the earlier 42-vertex construction.

The finite-covers directory contains the literal graphs, complete maximal independent-set universes, actual coloring requirements, exact integer lower-bound proofs, upper families, independent checkers, and review records. The third bridge's larger branch proof is stored losslessly as gzip and checked against both its compressed and decompressed identities.

The three 42-vertex examples also have complete three-edge-path certificates excluding every homomorphic compression into a smaller triangle-free graph. For the primary example, the bounded edge-deletion-and-identification exclusion is independently complete. A stronger all-edge-deletions certificate has been produced and is undergoing independent audit. Work has moved to a distinct triple-neighborhood augmentation while that audit completes.

## Parent conjecture status

The repository target R2.H2 requires an eventual bound for every sufficiently large consecutive index: for every m>=1 there must be K such that m*h3(k+1) <= (m+1)*h3(k) for all k>=K. The verified helper results and finite cases do not yet provide that uniform construction or bound.

Accordingly, official_checked, catalog_acceptance, novelty_claimed, and R2_H2_solved remain false. No global minimum order for six-chromatic triangle-free graphs is claimed. A consolidation of the already accepted 79 proofs into one source and full guard file is being checked as an integration step; it will not increase the distinct theorem count.

