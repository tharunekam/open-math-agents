# Verified Erdős 1013 progress and repository isolation

## Completed work

One exact catalog leaf, **Erdos1013.erdos_1013.parts.ii.R2.H1**, is proved and merged into the owner repository through [PR 8](https://github.com/tharunekam/open-math-agents/pull/8). Its proof passed Lean, the unmodified official checker, an independent source review, and the normal owner PR checker. Six additional research lemmas have separately passed Lean. **R2.H2 and the unconditional part-ii ratio limit remain unresolved.**

| Deliverable | Verified result |
|---|---|
| Exact R2.H1 proof | Merged at owner commit 3b6b263ff8e2e361638a5e5ba920cb7989d174dc |
| Owner reporting isolation | Guard commit 464c322f13d504bc7e7ab85e8cbb164c9b719615; full owner test suite passed |
| Exceptional-index research helper | Six kernel-checked theorems at d5a22b3bbd272e0ea1303f9085a25af1a7d303bf |
| Finite graph and asymptotic consequences | Independently reviewed ordinary proofs and computational certificates |
| Unconditional R2.H2 | No proof claimed |

All project writes in this run were confined to **tharunekam/open-math-agents**. There was no upstream submission. The shared coordinator retains the official_checked stage with separate owner-integration evidence.

## The exact accepted leaf

The hypothesis is that, for every integer m at least one, eventually

\[
m\,h_3(k+1)\le(m+1)\,h_3(k).
\]

The conclusion is

\[
\frac{h_3(k+1)}{h_3(k)}\longrightarrow1.
\]

The proof obtains positive denominators and monotonicity from actual finite graph witnesses and truncation, then applies an epsilon argument. It does not assume the parent conclusion.

- [Owner-hosted official verification](https://github.com/tharunekam/open-math-agents/actions/runs/46351274698): import build, proof and official checker exited zero.
- [Normal owner PR verification](https://github.com/tharunekam/open-math-agents/actions/runs/46354219963): success on the exact proof branch head.
- Proof SHA-256: c0262de13ca69107971524225a685e22ae26ee4e72c307e6767b8fb458acb5a3.
- Exact proof Git blob: 37eb99e44530cb498595f9499bad56b0913eef81.
- The root-qualified statement guard passed; the only reported axioms were propext, Classical.choice and Quot.sound.
- All 22 internal checksums of the original official-verification archive were independently checked.

The same proof blob and the three reporting scripts were read back from owner main at db230c690cf156e619ea19c172a35d978480b80e. See [exact-leaf verification](VERIFICATION.json).

## Six checked research lemmas

For m at least one, let B_m(K) count the strict multiplicative jumps indexed from 1 through K. The checked endpoint bounds are

\[
(m+1)^{B_m(K)}\le h_3(K+1)m^{B_m(K)},\qquad
B_m(K)\log(1+1/m)\le\log h_3(K+1).
\]

The helper also proves the corresponding generic product bound, the equality between the recursive count and its finite sum, and the equivalence between eventual absence of jumps and eventual stabilization of the cumulative count. The last equivalence is specialized to the actual root-qualified R2.H2.

[Research run 46356122330](https://github.com/tharunekam/open-math-agents/actions/runs/46356122330) compiled the accepted graph dependency and the helper with exit zero. Four independent signature guards and all six compiler-generated axiom reports passed. The guarded source SHA-256 is 18bbcfa010358342839c4551302f1f8384530a6729a372d1642afab610e9eaff. The full 15-entry archive manifest was verified, and all archive files are preserved verbatim.

The first helper attempt was correctly rejected on two Lean elaboration issues. The repair made the successor step explicit and marked the counting definition noncomputable. Its theorem propositions and verification guards stayed unchanged. The failed attempt and successful attempt have separate evidence records.

See [research verification](RESEARCH_VERIFICATION.json), [compiler output](verification/exceptional-count/hosted/kernel.log), and [archive checksums](verification/exceptional-count/hosted/SHA256SUMS). These six lemmas are research results, not six additional catalog closures.

## Repository isolation

The existing owner merge automation attempted to report PR metadata to an external desk. A five-file change now restricts credit, pending and ledger publication, including scheduled credit retries, to the canonical repository identity. On this owner fork those paths return before reading report PR data, requesting service OIDC, or assembling report payloads.

The patch preserves proof checking and in-repository merge processing. Independent offline tests checked missing, misleading and fork repository identities, as well as unchanged canonical request payloads. The [full owner test run](https://github.com/tharunekam/open-math-agents/actions/runs/46354055896) passed.

The [actual post-merge run for PR 8](https://github.com/tharunekam/open-math-agents/actions/runs/46354888930) logged the guarded skip exit. This verifies that the integration took the intended path. An existing anonymous latency GET contains no PR metadata or OIDC; it is separate from these reports.

Bounded publication audits matched the staged file hashes and found no recognized credentials, unrelated project source or excluded task labels in the reviewed deltas. This is evidence about these changes, not a blanket assertion about all historical activity. The public Lean, Mathlib and FormalConjectures dependencies were pinned build inputs fetched without project credentials.

## Reviewed mathematical consequences

The following are ordinary proofs and finite computations, with independent review. They have not been checked in Lean.

### Exact finite extension criterion

Let tau(F) be the least number of independent clone neighborhoods that, together with an apex, raise a triangle-free k-chromatic base F to chromatic number k+1. For k at least two,

\[
h_3(k+1)=1+\min_{\chi(F)=k,\;F\text{ triangle-free}}\bigl(|V(F)|+\tau(F)\bigr).
\]

Deleting the closed neighborhood of any vertex of an order-minimizing graph supplies the reverse inequality. The independent-neighborhood extension method has established literature context, credited in the [color-cover proof](remaining_core/next_step/COLOR_COVER.md).

The proof makes R2.H2 equivalent to obtaining near-minimum bases with sublinear clone cost for every sufficiently large k. The required uniform construction is not supplied.

### Explicit finite witness and obstruction

An explicit triangle-free graph with 22 vertices, 70 edges and chromatic number five was constructed and checked by two different exact methods. The numerical bound was already known; the deliverable here is a reproducible witness and its verification.

For that specific graph, a certificate of 22 colorings has pairwise-disjoint eligible neighborhood families, proving tau(F)=22. Full cloning attains that lower bound. In contrast, every odd cycle of odd order at least nine has tau(F)=3. Thus vertex-criticality alone cannot force full cloning.

See the [graph](remaining_core/next_step/witness_22.json), [cover restrictions](remaining_core/cover_bounds/COVER_EXCESS.md), [packing certificate](remaining_core/cover_bounds/W22_PACKING.json), and [standalone checker](remaining_core/cover_bounds/verify_packing.py).

### Quantitative progress on many indices

Set D_k=k(h_3(k+1)/h_3(k)-1). Combining the reviewed structural facts with the sourced growth envelope gives, for every fixed c greater than two,

\[
\underline d\{k:D_k<c\}\ge
\frac{c-2}{[4(c-1)^{c-1}]^{1/(c-2)}}.
\]

In particular, the set where h_3(k+1)-h_3(k) is less than 3h_3(k)/k has lower natural density at least **1/16**. Furthermore, for every g(k) tending to infinity, D_k<g(k) on a set of natural density one.

The [density proof](remaining_core/cover_bounds/DENSITY_OF_SMALL_OVERHEAD.md) provides the exact source theorems, their inversions, the weighted counting argument and a weaker self-contained probabilistic alternative. The graph growth inputs are Davies–Illingworth Theorem 1 and Hefty–Horn–King–Pfender Theorem 1.3; the displayed density consequences are derived in the note.

## The remaining mathematical gap

R2.H2 requires each fixed multiplicative-jump count to **eventually stop increasing**. A logarithmic endpoint bound, a density-one statement or a positive density of small normalized increments does not prove that.

The [stronger countermodel](remaining_core/cover_bounds/NORMALIZED_COUNTERMODEL.md) is an integer sequence satisfying quadratic-logarithmic growth, strictly increasing normalized values, the stronger increment lower bound, asymptotic quadrupling and an eventual factor-two upper bound. Its adjacent ratio still has limit superior 3/2. No graph realization is asserted. This shows why the numerical restrictions proved so far cannot by themselves close the uniform gap.

The next mathematical step needs a uniform graph construction or another argument that excludes infinitely many fixed-size ratio jumps. The accepted H1 proof and the six checked helper lemmas are complete; their unchanged checks need not be repeated. The shared CONTROL record is authoritative for lease ownership and the current research stage.

