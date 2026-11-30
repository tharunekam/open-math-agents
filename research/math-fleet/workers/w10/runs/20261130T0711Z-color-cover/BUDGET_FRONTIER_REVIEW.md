# Independent assessment of the finite cover budget

## Scope and source binding

This is a mathematical review of the remaining quantitative step, not a claim that the all-index ratio problem has been solved or that a new Lean run has passed.

The starting notes were read at repository commit [d8effeb0081765561a56872267dbde2c8e870aee](https://github.com/tharunekam/open-math-agents/commit/d8effeb0081765561a56872267dbde2c8e870aee), under research/math-fleet/workers/w02/runs/20261130T035641Z/remaining_core/cover_bounds/:

- [COVER_EXCESS.md](https://github.com/tharunekam/open-math-agents/blob/d8effeb0081765561a56872267dbde2c8e870aee/research/math-fleet/workers/w02/runs/20261130T035641Z/remaining_core/cover_bounds/COVER_EXCESS.md), Git blob 50e4612ed2127ac27e5079f79e802e6a0f68218b.
- [DENSITY_OF_SMALL_OVERHEAD.md](https://github.com/tharunekam/open-math-agents/blob/d8effeb0081765561a56872267dbde2c8e870aee/research/math-fleet/workers/w02/runs/20261130T035641Z/remaining_core/cover_bounds/DENSITY_OF_SMALL_OVERHEAD.md), Git blob 2b967c1987abe44c52de839ac9d5ef3d030ed6f4.
- [NORMALIZED_COUNTERMODEL.md](https://github.com/tharunekam/open-math-agents/blob/d8effeb0081765561a56872267dbde2c8e870aee/research/math-fleet/workers/w02/runs/20261130T035641Z/remaining_core/cover_bounds/NORMALIZED_COUNTERMODEL.md), Git blob fc92dd1f360190edd0aeff482df578b13432961f.

Write h_q for the literal minimum order of a finite triangle-free graph with chromatic number q. This is notation for the displayed defining minimum, not a new substitute declaration for the catalog h3. In the following, q >= 2.

## The exact budget and its two costs

The finite recurrence is

h_(q+1) = 1 + min_F (|V(F)| + tau(F,q)),

where F ranges over finite triangle-free graphs of exact chromatic number q. For a candidate F set t = |V(F)| - h_q. The minimum defining h_q ensures t >= 0. The recurrence becomes

h_(q+1) - h_q - 1 = min_F (t + tau(F,q)).

Thus the whole problem is the sum of two costs measured on the same base. Existence of bases with small excess and, separately, existence of bases with small cover number cannot be combined without preserving a common witness.

For a natural weight w, the exact pointwise condition is

w * h_(q+1) <= (w+1) * h_q

if and only if there exist t,r and an exact-q triangle-free graph on h_q+t vertices with an actual independent cover of size r such that

w * (t+r+1) <= h_q.

This follows from the author's weighted budget equivalence, the defining lower bound h_q <= |V(F)|, and cancellation. It is valid for w=0 as well: the inequality is then automatic, while finite graph and cover existence supply the right-hand witness. The informative approximation regime is positive w.

For each fixed positive w, an eventual construction satisfying this last inequality is the missing statement. The exact finite equivalence does not itself construct those witnesses.

## What every minimum graph decomposition gives

Let H attain h_(q+1), choose a vertex a, and let F_a be the graph outside its closed neighborhood. The already reviewed literal-minimum base theorem gives chi(F_a)=q. The actual clone family has size d_H(a). Replacing that family by a smaller attained independent cover would produce a smaller exact-(q+1) triangle-free graph, so the new optimality theorem gives

tau(F_a,q) = d_H(a).

The cardinal decomposition then yields

t_a + tau(F_a,q) = h_(q+1) - h_q - 1.

This holds for every vertex, not just a specially chosen vertex. Consequently, choosing a vertex of large degree decreases the excess t_a and increases the cover cost by exactly the same amount. Choosing a vertex of small degree does the reverse. A degree choice inside one already minimal H cannot by itself reduce the total budget.

It would be invalid to use a maximum-degree vertex to obtain a near-minimum base, use a different minimum-degree vertex to obtain a small cover, and treat the two conclusions as belonging to a common base.

## Review of the incidence inequalities

No mathematical defect was found in the general deletion arguments of COVER_EXCESS.md. Their hypotheses and directions matter.

For an independent original set S, delete S together with all clones whose neighborhoods avoid S. This union is independent. The remaining graph must require at least q colors, because recoloring one deleted independent class increases chromatic number by at most one. Its order is h_q+t+1-|S|+c(S), giving

c(S) >= |S|-t-1.

The extra 1 is the apex left in this residual graph; dropping it without an additional argument would be an error. Applying this inequality to every subset of S justifies the stated Hall-deficiency bound with t+1 auxiliary right vertices.

Deleting a maximum independent original set together with the apex is also an independent deletion. It gives

t+r >= alpha(F).

For each vertex v of the extension, its open neighborhood is independent. After that neighborhood is deleted, v is isolated. Since q >= 2, deleting the isolated v does not remove the required q colors. The resulting order bound gives the pointwise degree estimates and |I_j| <= t+r-1.

The summed incidence inequality additionally uses minimality of the cover family: every chosen neighborhood must be needed by some coloring requirement, and therefore contains at least q-1 vertices. This premise should remain explicit if that inequality is formalized.

All these estimates constrain a proposed small budget from below. They supply no upper bound forcing a good cover to exist. They are consistent with t and tau both being o(h_q).

The vertex-critical-base conclusion r >= q in the note must not be applied to an arbitrary exact-q base. In general, a base can have a one-set independent cover: take a vertex-critical triangle-free (q+1)-chromatic graph, delete one vertex, and use its old neighborhood as the sole cover set. Every q-coloring of the remainder uses all q colors on that neighborhood. Such a base need not be vertex-critical itself.

The separate 22-vertex packing certificate was not rerun in this review. Its reported result concerns the specified certified graph. It does not imply that every order minimizer has tau equal to its vertex count.

## Review of the density conclusion

The external constants used in the density note are supported by the stated primary results:

- [Davies and Illingworth, Theorem 1, arXiv:2107.12288v2](https://arxiv.org/html/2107.12288v2) give the universal triangle-free chromatic bound with leading coefficient 2.
- [Hefty, Horn, King and Pfender, Theorem 1.3, arXiv:2510.19718v3](https://arxiv.org/html/2510.19718v3) give, for every fixed positive epsilon and all sufficiently large n, a triangle-free n-vertex graph with independence number below (1+epsilon)sqrt(n log n).

The inversions in the note correctly yield the two-sided constants 1/2 and 2 for h_q/(q^2 log q). In the fixed-scale interval argument, the leading ratio of these constants is 4, explaining the log 4 term. The decreasing-weight rearrangement and its uniform harmonic-sum error give the stated lower natural-density estimate; the optimization at c=3 gives 1/16. The summation-by-parts argument also correctly gives the tail estimate tending to zero as c grows.

The quantifier conclusion remains density one for every diverging threshold g(q). It does not give all sufficiently large q. In particular, choosing g(q)=o(q) gives sublinear total overhead on a density-one set, while allowing infinitely many exceptional indices. The supplied numerical countermodel has genuine sparse adjacent jumps despite normalized monotonicity, a quadratic-logarithmic envelope and asymptotic doubling. No graph realization of that countermodel is asserted or needed for its limited purpose: it blocks an inference using those numerical restrictions alone.

## A concrete additional obstruction: false twins

The author proposed the following new transport, whose mathematical argument is valid for arbitrary universes and all natural palettes and family sizes.

If p:W->V is surjective and F=G.comap p, then

HasIndependentCover(F,k,m) iff HasIndependentCover(G,k,m),

and consequently tau(F,k)=tau(G,k).

For the direction from G to F, choose a right inverse s of p, pull an arbitrary coloring of F back along s, and use inverse-image cover sets. The section lifts all resulting color witnesses into those sets.

For the direction from F to G, use image cover sets and pull each coloring of G back along p. If two distinct images were adjacent in G, their preimages would be adjacent in F, contradicting independence. This direction does not require surjectivity. Equality of the full sets of attainable cover sizes proves equality of their natural infima, without a minimum-attainment hypothesis.

For finite graphs this means that adding any number of independent false twins can increase excess order but cannot decrease tau. A small-overhead construction must change more than vertex multiplicities. This is a concrete structural restriction on a possible construction, not a new all-index upper bound.

## Recommended next target

First obtain actual kernel acceptance for the repaired consolidated source and all complete independent guards; the first-six run was rejected and provides zero new accepted pairs.

For further mathematics, the exact normalized budget formulation above is the clean interface to the remaining goal. A construction should deliver one finite exact-q triangle-free base and one explicit independent cover while tracking t+r+1 together. The false-twin invariance is a useful next finite theorem because it rules out a specific ineffective construction. Further numerical envelope or density improvements alone will not fill the missing uniform quantifier.

