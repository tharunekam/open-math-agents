# Independent review: monodromy, proper triples, and scalar projection

**Verdict:** the monodromy/irreducibility portion is sound for an absolutely
irreducible complex plane curve of degree at least four, including singular
curves. The scheduled handoff needs the purity and finite-fiber arguments below
to extend its generic statement to every proper triple. With that extension,
one obtains a single irreducible scalar surface of uniformly bounded degree.
This is an ordinary mathematical review, not a Lean proof or an exact H1
submission. The group-alternative and popularity-to-H1 steps are separate audits.

## 1. Exact primary source and hypotheses

Let `C̄ ⊂ P²_C` be the projective closure of an absolutely irreducible affine
plane curve `C` of degree `δ`, where `4 ≤ δ ≤ d`. It is integral, proper, and
nondegenerate. Smoothness of `C̄` is not required.

Kadets, **Proposition 1.1**, states that the sectional monodromy group is `S_δ`
in characteristic zero, under the integral/nondegenerate/proper setup preceding
that proposition. **Lemma 2.1** supplies the finite, generically étale degree-δ
sectional covering. **Remark 3.5** explains the characteristic-zero argument
using double transitivity and a transposition. These are the applicable results;
the later positive-characteristic space-curve classification is unnecessary.
See [Kadets, arXiv v4, pp. 1, 3, 9](https://arxiv.org/pdf/1809.07293), published
as [J. London Math. Soc. 103 (2021), 314–335](https://doi.org/10.1112/jlms.12375).

The [corrigendum](https://doi.org/10.1112/jlms.12699) concerns a characteristic-7
trinomial classification case, and does not change this characteristic-zero
proposition.

For the catalog obligation, irreducibility over `ℝ` alone is insufficient for
this invocation. Its non-absolutely-irreducible case needs the separate
finite-real-zero-set reduction already identified in the prior w05 review.

## 2. Generic proper-triple correspondence

Let `U ⊂ (P²)*` be the nonempty open set of lines whose intersections with `C̄`
consist of δ distinct smooth points. Shrink it, if desired, to exclude lines
through the finitely many points at infinity. This still leaves a nonempty open
set, and all its intersection points then lie in the affine curve.

Over `U`, form the ordered-triple cover

```
T_U = { (L,a,b,c) : L ∈ U; a,b,c ∈ C∩L; a,b,c pairwise distinct }.
```

It is finite étale of degree `δ(δ−1)(δ−2)`. The monodromy action on its fiber is
the action of `S_δ` on ordered triples of distinct elements, which is transitive.
Thus the cover is connected. Since its base is smooth and it is étale, it is
normal; connectedness therefore implies irreducibility. Forgetting `L` is an
isomorphism onto the corresponding proper-collinearity locus because the first
two distinct points determine their line.

This establishes the generic claim, including for a singular curve. It does
not yet justify discarding all nontransverse sections from an arbitrary finite
input set.

## 3. Every proper triple lies in the same irreducible closure

The following additional argument closes that generic-to-global gap.

In `C³ ⊂ A⁶`, write the collinearity equation as

```
D(a,b,c) = det [[1,ax,ay],[1,bx,by],[1,cx,cy]] = 0.
```

The polynomial has total degree two. It is not identically zero on `C³`, since
the curve is not a line. The product `C³` is irreducible of dimension three, so
its intersection with this hypersurface has pure dimension two. Removing the
three pairwise diagonals leaves the locally closed proper-triple locus `T°`,
still pure of dimension two. The dimension assertion is the standard proper
hypersurface statement recorded as Lemma A.1 in the
[Raz–Sharir–de Zeeuw appendix](https://arxiv.org/pdf/1504.05012).

The line map `T° → (P²)*` has finite fibers: a line cannot be a component of
the irreducible degree-δ curve, and consequently meets it in at most δ distinct
points. Each fiber has at most `δ(δ−1)(δ−2)` ordered triples. The complement
of `U` in the dual plane has dimension at most one. Therefore no two-dimensional
component of `T°` can be supported over that complement. Every irreducible
component of `T°` meets `T_U`, which is already irreducible. Hence `T°` itself
is irreducible.

Put `T = closure(T°)` in `A⁶`. It is one irreducible surface, and **every proper
collinear triple belongs to T**, including triples on tangent sections, sections
through singular points, and other nontransverse sections. Those exceptional
triples are boundary subsets of this same surface, not independent components.

One must remove the geometric pairwise diagonals before taking this closure.
The complete determinant locus is reducible: each diagonal has dimension two.
Projecting that complete locus would retain the scalar planes `x=y`, `x=z`,
and `y=z`, recreating reducible elimination data. The proposed repair concerns
the proper-triple component, not the unmodified determinant elimination ideal.

## 4. Uniform degree bound and a suitable scalar projection

The product `C³` has degree `δ³`, and the collinearity determinant has degree
two. Generalized Bézout and selection of the proper-triple component give

```
degree(T) ≤ 2δ³ ≤ 2d³.
```

The degree facts used here are Theorem A.2 and the product-degree discussion in
the same primary appendix. Its Lemma A.8 states that a linear projection followed
by closure does not increase degree.

For each finite real input set `S ⊂ C`, choose a real linear coordinate `λ` with
both of the following properties:

1. The projection center on the line at infinity is outside `C̄`.
2. `λ` is injective on `S`.

Both can be achieved simultaneously by avoiding finitely many directions: the
directions determined by `C̄` at infinity and those determined by differences
of pairs in `S`. After a real linear change of coordinates, the defining equation
is monic of degree δ in the other coordinate, up to a nonzero scalar. Thus
`λ:C→A¹` is a finite surjective morphism, with every point fiber of size at most
δ. It need not be globally injective on the complex curve.

Consequently the product map `λ³:C³→A³` is finite. Its restriction to the closed
surface `T` is finite, with point fibers of size at most `δ³`. Its image `Y` is
already closed, is irreducible, and has dimension two. It is therefore defined
by one irreducible polynomial `G∈C[x,y,z]`, with

```
Δ := degree(G) = degree(Y) ≤ 2d³.
```

This bound is independent of the coefficients of the original curve, of the
chosen admissible projection, and of the size or arrangement of `S`. Since
`λ` is injective on `S`, its product maps are injective on the finite tuples
whose cardinalities occur in H1.

Every endpoint-pair projection `T→C²` is dominant: for a generic pair of
distinct points its secant line is transverse, and its remaining `δ−2`
intersection points provide proper third points. Composing with `λ²` shows
that all three coordinate-pair projections `Y→A²` are dominant. Therefore
`G` depends on all three variables. In characteristic zero, none of its three
partial derivatives is the zero polynomial.

## 5. Exceptional fibers: precise limitations

There are infinitely many exceptional lines in general, including tangents
and pencils through singular points. Their dual locus is lower dimensional;
it is not in general a finite list of lines. Likewise, a finite input set may
be chosen to contain singular points or points on exceptional sections. No
claim that an arbitrary `S` is generic is valid.

The proof above avoids that issue for incidence membership: it puts **all**
proper triples into the same closed surface before projection. Hence their
scalar images satisfy `G=0` without deleting exceptional triples. A later
argument may count all points on the resulting scalar correspondence curves
as an overestimate.

Do not strengthen the projection conclusions incorrectly. The three-coordinate
map `T→Y` is finite, but the individual coordinate-pair projections of the
closures need only be generically finite. For example, at an ordinary node `p`,
secants between the two local branches can approach a varying line through `p`.
Their third intersections show that the boundary can contain `{p,p}×C`.
After scalar projection this can produce a vertical line over one exceptional
coordinate pair. This does not contradict irreducibility or the degree bound.
It does rule out asserting that every pair fiber is finite merely because
`λ` is injective on `S`. Bounded exceptional scalar parameters and curve-family
degeneracies must be handled by the appropriate algebraic lemmas in the
popularity argument.

For the separate local group-alternative argument, a coherent regular lift
exists. Remove the finite set of singular/critical points of `λ` from each
factor, and remove the inverse image of the singular locus of `Y`. These are
proper subsets of `T`, since all factor projections are dominant and `T→Y`
is finite and dominant. Choose one proper triple in the remaining open set.
Each factor of `λ³` is locally biholomorphic there. Its proper-triple surface
germ maps onto the smooth `Y` germ, so one may pull back a local scalar relation
on that single sheet. Choosing three unrelated preimages of scalar coordinates
would not establish this claim.

## 6. Comparison with the exact H1 and remaining work

The exact reduction uses real-irreducible input polynomials, arbitrary finite
sets, a small exceptional set of **parameter pairs**, full-universe common
neighbors, and counts of distinct **parameter pairs**, including self when the
threshold holds. The monodromy argument alone establishes none of the final
popularity inequalities.

The packet now available for that separate argument is precise: one closed
irreducible proper-triple surface containing every relevant triple; one finite
scalar projection injective on the input set; one irreducible scalar polynomial
of degree at most `2d³` with all partials nonzero; and a coherent regular local
sheet for a group-alternative transfer. These facts repair the mixed-factor
problem at this stage.

Still required for a complete catalog proof are the separate exclusion of the
group-related alternative, the exact Proposition 2.5 curve-family/parameter
multiplicity transfer, the real-versus-absolute-irreducibility case split, and
the quantifier/budget accounting producing `M,N` uniformly from `d,η`. No
Lean formalization of the algebraic geometry is supplied here. No target claim,
submission, acceptance, or catalog-solve credit is asserted.

## Sources and provenance

- Kadets: DOI `10.1112/jlms.12375`, arXiv `1809.07293v4`, Proposition 1.1,
  Lemma 2.1, Remark 3.5. Singular curves are allowed by its stated integral
  setup. The later characteristic-7 corrigendum has been checked.
- Raz, Sharir, de Zeeuw: arXiv `1504.05012v1`, Appendix A, Lemma A.1,
  Theorem A.2, Lemma A.8. The arguments in Sections 2–5 above are this review's
  deductions, rather than claims quoted as additional theorems of Kadets.
- Scheduled handoff: `SCHEDULED-HANDOFF.md`, recorded completion
  `2026-11-30T03:07:45.251637Z`.
- Exact local comparison: `w05-independent-review/exact-reduction.lean`,
  SHA256 `04419cf4e0939b768258969e6ea2296e7c99c3cdc57ff3a40d929cfc95c7e0ea`.
