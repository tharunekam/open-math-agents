# The next mathematical frontier after the finite recurrence

## Exact repository target

At owner-repository main snapshot
`56874291a02b0ae0984d9e390993087dd65f5ea4`, the reduction
[`reductions/Erdos1013.erdos_1013.parts.ii.R2.lean`](https://github.com/tharunekam/open-math-agents/blob/56874291a02b0ae0984d9e390993087dd65f5ea4/reductions/Erdos1013.erdos_1013.parts.ii.R2.lean)
has Git blob `e7be8de4faaf2eb62839ea36be8fc5ea1207e753`.
Its remaining proposition is exactly

```lean
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    m * Erdos1013.h3 (k + 1) ≤ (m + 1) * Erdos1013.h3 k
```

The pinned FormalConjectures definition of `h3` is literally the
natural-number infimum of finite triangle-free graphs of exact chromatic
number. It is the same defining set used in the finite recurrence,
up to the displayed natural-number coercions and shifted index.
The pinned source also labels the ratio-limit theorem research open.

Source:
[FormalConjectures 1013, pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/1013.lean),
Git blob `a188dab74530bf34b74e25702e5f78ca3772cf73`.

## Exact next obligation

Write `h(k)=h3(k)`. For every natural `m≥1`, prove that for all
sufficiently large `k≥2` there exist natural numbers `n,r` and a graph
`F : SimpleGraph (Fin n)` such that:

1. `F.CliqueFree 3`;
2. `F.chromaticNumber = k`;
3. there is an actual independent color-cover family indexed by `Fin r`;
4. `m * (n + r + 1) ≤ (m + 1) * h(k)`.

This is mathematically equivalent to H2 through the checked literal
finite recurrence and its attainment proofs. A catalog-module wrapper
remains a separate compilation obligation. The formulation is not a
stronger unproved assumption silently added to H2.

The forward implication chooses an attained optimal base and its attained
minimum cover. The reverse implication constructs the corresponding
triangle-free `(k+1)`-chromatic extension. Its order is `n+r+1`, hence
`h(k+1)≤n+r+1`.

The checked `literal_cover_budget_iff` proves the full pointwise form
for every natural weight and budget, including zero weight. Specialize
the budget to `(m+1)*h(k)`. The finite lower boundary `k≥2` is harmless
for the eventual statement: enlarge any threshold to at least two.

Since the definition of `h(k)` gives `h(k)≤n`, write `n=h(k)+t`.
The exact same obligation becomes

```
m * (t + r + 1) ≤ h(k).
```

Thus both base excess and cover size must be small on the required scale.
The apex contributes the explicit extra one. Choosing an attained cover
permits replacing `r` with `tau F k`.

## New finite structural information

The checked `tau_base_eq_clone_card_of_literal_minimum` proves:
for every vertex `a` of every minimum-order triangle-free graph `G`
at the next chromatic number,

```
tau (baseAt G a) k = card (CloneAt G a).
```

This is stronger than the cover upper bound supplied by the actual
decomposition. A smaller cover would reconstruct a smaller graph of the
same chromatic number, contradicting the literal order minimum.
Consequently every vertex decomposition realizes the same optimal total
cost:

```
card (OriginalAt G a) + tau (baseAt G a) k + 1 = card G.
```

This theorem supplies optimality, not a bound forcing that total
increment to be sublinear.

## A concrete obstruction to an easy construction

The checked `independent_cover_comap_iff_of_surjective`
proves that, whenever `p : W → V` is surjective,

```
HasIndependentCover (G.comap p) k r ↔ HasIndependentCover G k r.
```

Therefore `tau (G.comap p) k = tau G k`, without finiteness, exact
chromatic-number, or attainment hypotheses. Such a comap is an arbitrary
nonempty independent blowup of the original vertices. Adding false twins
can increase the base order but cannot decrease its cover infimum.
A useful construction must do more than change the multiplicities of
existing neighborhoods.

The proof uses image families in one direction and preimage families
plus a section of `p` in the other. Invariance is obtained by equality
of the complete admissible-size sets.

## What remains genuinely unresolved here

The uniform existence statement above is the remaining R2.H2 core.
The finite recurrence, minimum-cover optimality, exact budget equivalence,
and blowup invariance do not prove it.

The inspected repository already contains ordinary mathematical
density estimates for favorable indices and an abstract sequence model
with infinitely many exceptional adjacent jumps despite strong
quadratic-logarithmic growth and other numerical restrictions.
These show why density or the recorded numerical growth controls alone
do not supply H2's all-sufficiently-large-indices quantifier.
The countermodel is not a graph realization or a counterexample to H2.

Sources:
- [Density of small overhead](https://github.com/tharunekam/open-math-agents/blob/d8effeb0081765561a56872267dbde2c8e870aee/research/math-fleet/workers/w02/runs/20261130T035641Z/remaining_core/cover_bounds/DENSITY_OF_SMALL_OVERHEAD.md),
  blob `2b967c1987abe44c52de839ac9d5ef3d030ed6f4`.
- [Normalized abstract countermodel](https://github.com/tharunekam/open-math-agents/blob/d8effeb0081765561a56872267dbde2c8e870aee/research/math-fleet/workers/w02/runs/20261130T035641Z/remaining_core/cover_bounds/NORMALIZED_COUNTERMODEL.md),
  blob `fc92dd1f360190edd0aeff482df578b13432961f`.
- [Cover-excess restrictions and finite examples](https://github.com/tharunekam/open-math-agents/blob/d8effeb0081765561a56872267dbde2c8e870aee/research/math-fleet/workers/w02/runs/20261130T035641Z/remaining_core/cover_bounds/COVER_EXCESS.md),
  blob `50e4612ed2127ac27e5079f79e802e6a0f68218b`.

The fourteen additions through blowup invariance passed actual pinned
Lean verification in owner-repository run
[46376778981](https://github.com/tharunekam/open-math-agents/actions/runs/46376778981),
with the complete independent guards and allowed axiom reports audited.
Together with the nineteen previously checked statements, this gives
thirty-three distinct checked helper theorems. This does not assert
official catalog acceptance or a proof of R2.H2.

The later isolated-extension, independent-deletion, set-incidence, and
pointwise degree/excess appendices remain separate source candidates
until their own exact guards and actual kernel evidence are accepted.

