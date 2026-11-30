# Independent audit: RSZ transfer to the exact Erdős 101 H1

Reviewer: `eligible_sequence_target`. This audit covers the scalar RSZ argument and the exact H1 transfer. Sectional monodromy is a conditional input, independently assigned to another reviewer. No Lean development, catalog claim, submission, or acceptance is made here.

## Verdict

**Conditional transfer passes.** Once a single, globally covering irreducible scalar hypersurface with the properties below is obtained, the RSZ primal-curve argument gives the exact H1 partner bound, including the full untrimmed neighbor domain and self. There is no remaining mismatch between those filters and RSZ's curve-intersection statement.

The scheduled handoff is still not a complete proof by itself. Generic irreducibility must be upgraded to coverage of every proper triple; the projection must preserve dimension and supply uniform degree bounds; the scalar polynomial must depend on every variable; and the group alternative must be excluded through a valid local lift. Finite injectivity on the input set alone does not establish that local lift. The final monodromy/geometric packet needs to state and justify these points. The transfer below identifies exactly how they are used.

## Primary source and precise cited interfaces

Primary source: Raz, Sharir, and de Zeeuw, *Polynomials vanishing on Cartesian products: The Elekes–Szabó Theorem revisited*, [arXiv:1504.05012v1](https://arxiv.org/abs/1504.05012v1), 20 April 2015. Page numbers below refer to its 37-page PDF.

The scalar setup requires an irreducible trivariate polynomial with nonzero partial derivatives. Its primal curves are defined in equation (1), [p. 7](https://arxiv.org/pdf/1504.05012v1#page=7). Lemma 2.3 bounds their degree by `D²` outside a finite exceptional parameter set. Definition 2.4 and Proposition 2.5(a), [p. 8](https://arxiv.org/pdf/1504.05012v1#page=8), provide a parameter exception of degree `O(D¹¹)` unless the analytic group alternative holds. Definition 2.7(a) concerns full curve intersections; curve multiplicity is retained. The subsequent argument gives thresholds `(D⁶,D⁴)`, [p. 9, including footnotes 4–5](https://arxiv.org/pdf/1504.05012v1#page=9). Theorem 6.1, [pp. 27–29](https://arxiv.org/pdf/1504.05012v1#page=27), bounds proper collinear triples except for line/cubic unions. Its projection and local analytic argument is on p. 28. Appendix A.3–A.4, [pp. 33–35](https://arxiv.org/pdf/1504.05012v1#page=33), supplies the degree, intersection, finite-grid, and projection tools.

No long source excerpt is reproduced. The application and deductions below are the reviewer's transfer argument.

## Exact target semantics

The target is `OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2.H1`, read directly in `w05-independent-review/exact-reduction.lean`, SHA256 `04419cf4e0939b768258969e6ea2296e7c99c3cdc57ff3a40d929cfc95c7e0ea`.

It requires constants `M,N` chosen before `n,S,F`, depending only on `d,eta`. For every admissible finite planar set, at most `eta*n²` parameter pairs may be removed. Each remaining pair `v` must have at most `M` remaining partners `w` sharing more than `M` neighbors in the **original full `S×S`**. The partner `w=v` is included. The two quadruple relations in the common-neighbor filter may use different witnesses; each individual quadruple relation requires one witness shared by its two lines.

The geometric relation additionally excludes repeated endpoints/witnesses and coinciding lines. A scalar algebraic superset need not characterize those exclusions exactly: a one-way inclusion suffices for the required upper bounds.

## 1. Geometric input packet needed beyond generic irreducibility

For an absolutely irreducible complex plane curve `C` of degree `4≤δ≤d`, let `T` be the closure of all ordered proper collinear triples in `C³`. The sufficient packet is:

1. `T` is one irreducible surface, and **every** proper triple belongs to it, including triples on exceptional, tangent, or singular line sections.
2. `deg T≤2d³` in the affine six-coordinate embedding.
3. A real linear projection `lambda:C→C` can be chosen finite, generically unramified on the smooth curve, and injective on the given finite `S`.
4. `W=lambda³(T)` is a two-dimensional irreducible hypersurface, with defining irreducible polynomial `h(X,Y,Z)` of degree `D≤D0:=2d³`; every partial derivative of `h` is nonzero.
5. Some proper regular triple of `T` lies above the smooth locus of `W`, with the coordinate projections locally invertible, and its local `T` sheet fills the local scalar hypersurface.

The main author has supplied a proposed justification of this stronger packet for its separate monodromy audit: the proper determinant locus is pure two-dimensional; the map sending a proper triple to its line has finite fibers; therefore no component can be supported over the lower-dimensional nontransverse-line locus. An irreducible generic ordered-triple cover then controls every component. The finite scalar projection preserves closedness, dimension and irreducibility; the four defining equations have degree product at most `2d³`. Generic secants give dominance of each endpoint-pair projection, which excludes a missing scalar variable. These are the right ingredients; they must appear in the final geometric proof rather than being replaced by an assertion about generic fibers only.

The finite input set imposes finitely many extra forbidden directions, so finite injectivity can be imposed together with a generic finite projection. The choice may depend on `S,C`; all degree bounds used below must still depend only on `d`.

Only dominance, and generic finiteness where needed, is asserted for coordinate-pair projections. Their special fibers need not all be finite: at singular points the closure can acquire diagonal fibers such as a family supported above a collapsed pair. The globally finite map used here is the full product projection `lambda³:T→W`. Degenerate pair parameters are left to RSZ's exceptional set; injectivity on the finite `S` is not used to erase them without justification.

## 2. Correct coordinate correspondence

Put `A=lambda(S)`. Use the scalar variables in the following order:

| Scalar role | Geometric role |
| --- | --- |
| `X` | shared collinearity witness |
| `Y` | endpoint belonging to the parameter pair `v` |
| `Z` | endpoint belonging to the neighbor pair `u` |

For a parameter pair `v=(v1,v2)`, write `a(v)=(lambda(v1),lambda(v2))`. Define

`Gamma_(y,y') = closure { (z,z') : exists x, h(x,y,z)=0 and h(x,y',z')=0 }`.

If the actual quadruple relation `Q(v,u)` holds with witness `t∈S`, both ordered triples `(t,v1,u1)` and `(t,v2,u2)` are proper and collinear. Therefore `a(u)∈Gamma_a(v)`. If `u` is a common neighbor of `v,w`, the two witnesses can differ, and the same argument gives

`a(u) ∈ Gamma_a(v) ∩ Gamma_a(w)`.

Since `lambda` is injective on `S`, `a` is injective on `S²`. Thus the actual common-neighbor count is bounded by the number of distinct complex points in this intersection. This argument uses every original neighbor; nothing is removed from `S²`.

## 3. Why the group alternative needs a local-sheet argument

It is not valid to choose three arbitrary preimages of three scalar coordinates and infer that they form a collinear triple. Finite projection generally has several branches. Injectivity on `S` does not resolve this issue away from that finite set.

Instead use item 5 of the geometric packet. At a proper regular triple, shrink pairwise disjoint neighborhoods in `C` so the three coordinate maps are biholomorphic. Choose the triple above the smooth scalar surface and away from the projection's branch/exceptional loci. The local projected proper-triple sheet then equals the local scalar hypersurface. An analytic additive representation of `h=0` consequently pulls back to an equivalent local collinearity relation on these three chosen neighborhoods.

That local additive relation would create arbitrarily many quadratic-size proper triple families: take arithmetic progressions of length `m` in the first two analytic coordinates, and the negatives of their sums in the third. The third set has at most `2m-1` points, while there are `m²` collinear triples. Shrinking the step keeps all points in the neighborhoods; their disjointness makes every triple proper. This contradicts the subquadratic bound of Theorem 6.1 for three copies of an irreducible curve of degree at least four. Thus `h` cannot have the group alternative.

This is a precise way to use Theorem 6.1. Its statement is an incidence bound with exceptional curve types, not a directly substitutable theorem saying that every scalar projection is nongroup. The local lift supplies the missing implication.

## 4. Scalar branch contamination and parameter multiplicity

The scalar relation can admit triples whose geometric lifts are not the intended ones. Likewise, two scalar equations with the same `X` can arise from different geometric lifts of that scalar witness. This only enlarges `Gamma`. For the H1 upper bound, enlargement is harmless once the *single irreducible* equation satisfies RSZ's hypotheses and its nongroup alternative has been proved.

The group-alternative exclusion is the place where a converse local correspondence is essential; the neighbor-count transfer itself needs only the one-way inclusion above. This separates two often conflated issues.

Do not replace the family by a set of distinct curve shapes. Distinct good parameter pairs can define the same curve. They remain different parameters because `a` is injective on `S²`, and the RSZ popularity definition counts parameter points. Consequently repeated curves are counted with their full multiplicity, just as H1 counts different partners. The same counting includes the parameter itself when its curve is nonempty.

## 5. Direct partner bound with no neighbor trimming

Let `E` be the exceptional **parameter** variety given by the primal part of Proposition 2.5, and take

`Bad = { v∈S² : a(v)∈E }`.

For `v∉Bad`, every component of `Gamma_a(v)` is contained in at most `D⁴` allowed parameter curves, and `Gamma_a(v)` has at most `D²` components. Hence at most `D⁶` parameter pairs `w` can share a component with it, counting multiplicity and self. A curve that shares no component has at most `D⁴` intersection points with it. Empty curves contribute no neighbors.

Choose `M=D0⁶`, where `D0=2d³`. If the actual common-neighbor count exceeds `M`, the complex intersection has more than `D⁴` points, so a component must be shared. There are at most `D⁶≤M` such good partners. This is exactly the H1 condition.

Only the primal assertion and full curve intersections are needed. The dual exceptional set and the restricted incidence-point set used elsewhere in RSZ's proof need not be introduced here. Importing a conclusion only for neighbors outside that dual exception would fail to match H1; the argument above avoids that weakening entirely.

## 6. Uniform exceptional budget and constants

Let `B(D0)` be an integer uniform bound furnished by the `O(D¹¹)` parameter-exception estimate, including both curve degrees and isolated points. Its existence is uniform over coefficients and the chosen projection. It can be taken `O(D0¹¹)`; no numerical value of its absolute constant is asserted here.

For a nonempty scalar set `A`, the finite-grid bound applied to the one-dimensional part, plus the isolated-point count, gives

`|E∩A²| ≤ B(D0)*|A| + B(D0) ≤ 2B(D0)*|A|`.

Put `K(d)=2B(2d³)`. Then `|Bad|≤K(d)*|S|≤K(d)*n`. Choosing `N≥max(1,ceil(K(d)/eta))` makes this at most `eta*n²`. Empty `S` is immediate. These constants are chosen before the input curve and point set. A conservative explicit popularity choice is `M=(2d³)⁶=64d¹⁸`; the exceptional coefficient is `O(d³³)`.

The exact target assumes irreducibility over the reals, which need not be absolute irreducibility. If a real-irreducible polynomial splits over the complexes, its real zero set lies in the intersection of distinct conjugate factors. A Bézout bound gives at most `d²` real points. In that case delete all of `S²`, whose size is at most `d⁴`. Taking also `N≥ceil(d⁴/eta)` and `N≥1` suffices since `eta*n²≥eta*n≥d⁴`.

Thus a safe common choice is

`M=(2d³)⁶`,

`N≥max(1, ceil(K(d)/eta), ceil(d⁴/eta))`.

This discussion is for `d≥4`; for smaller `d` the target's curve-degree hypotheses are inconsistent. The no-five-collinear hypothesis is not required by this transfer argument, which is harmless because proving a stronger statement suffices.

## Outstanding gates and stopping point

| Gate | Disposition |
| --- | --- |
| RSZ variable mapping and exact H1 filters | Passed by the explicit inclusion and injection argument above. |
| Duplicate parameter curves and self | Passed; parameter multiplicity is retained. |
| Uniform constants and exceptional budget | Passed conditionally on the uniform scalar degree packet; explicit safe choices given. |
| Group alternative | Excluded conditionally on the proper regular local-sheet lift; arbitrary independent preimages are insufficient. |
| Generic irreducibility to every proper triple | Must be justified in the separate monodromy/geometric audit; the proposed purity/finite-line-fiber argument is the appropriate strengthening. |
| Scalar hypersurface, all partials nonzero, local lift | Must be stated with the finite-projection and generic-regularity justifications in that packet. |
| Real nonabsolute case | Requires the conjugate-factor/Bézout argument outlined above. |
| Lean implementation and exact catalog admission | Not attempted or established here. |

The ordinary transfer is now concrete and reviewable. The next mathematical handoff should combine it with the independently audited geometric packet. It should not claim H1 complete from the scheduled five-point outline alone, and should not turn this audit into another broad formalization project before catalog feasibility and ownership are resolved.

## Evidence binding

- Scheduled handoff SHA256: `ab63ab5bbb926c6d0b7267a33a0ed3d681e3a3f18af38a21725e38fff1159de0`.
- Exact H1 source SHA256: `04419cf4e0939b768258969e6ea2296e7c99c3cdc57ff3a40d929cfc95c7e0ea`.
- Primary paper version and section/page citations are recorded above.
- All accepted Lean artifacts were preserved. New Lean checks, catalog claims, PRs, submissions, and acceptances in this audit: zero.
