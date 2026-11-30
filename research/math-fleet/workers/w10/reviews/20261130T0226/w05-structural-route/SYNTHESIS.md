# Erdős 101: combined structural-route review

## Disposition

The three independent reviews support a coherent ordinary mathematical route to
`Erdos101.erdos_101.R1.H2.R1.H1.R2.H1`. They resolve the specific global-coverage,
parameter-multiplicity, and full-neighbor-domain gaps in the scheduled outline.
This is a research handoff, not a Lean proof, a catalog closure, or a novelty
claim. The substantial algebraic geometry and incidence theorems used below are
not currently available as the required Lean interfaces in the audited runtime.

The exact reduction source has SHA256
`04419cf4e0939b768258969e6ea2296e7c99c3cdc57ff3a40d929cfc95c7e0ea`.
The original scheduled outline is preserved in `SCHEDULED-HANDOFF.md`.
`MONODROMY_REVIEW.md`, `TRANSFER_REVIEW.md`, and `FORMALIZATION_AUDIT.md`
contain the detailed arguments, source locations, and bounded library audit.

## How the arguments fit together

For an absolutely irreducible complex plane curve of degree between four and
`d`, consider the locus of ordered, pairwise distinct collinear triples.
Characteristic-zero sectional monodromy is the full symmetric group, so the
cover of ordered distinct triples over transverse lines is irreducible. The
proper determinant locus has pure dimension two, and its map to the dual plane
has finite fibers. Consequently none of its components can be supported over
the at-most-one-dimensional exceptional-line locus. Its closure is therefore
one irreducible surface containing **every proper triple**, including those on
tangent sections and sections through singular points.

This global argument is essential. Merely proving a statement on a generic
open set would leave uncontrolled omissions when the finite input set contains
exceptional points. The combined route does not omit any genuine proper triple.
The diagonal components of the raw determinant locus must still be removed
before taking the proper-triple closure.

Choose a real linear coordinate whose projection is finite on the complex
curve and injective on the given finite set. Both conditions can be imposed
by excluding finitely many directions. Its product projection takes the
proper-triple surface to a closed irreducible scalar hypersurface of degree
`D ≤ D0 := 2*d^3`. Generic secants show dominance of every coordinate-pair
projection; thus the defining polynomial depends on all three variables.
Only the full product projection is asserted to be finite everywhere.
Individual coordinate-pair projections can have exceptional positive-dimensional
fibers, which belong in the scalar parameter exception.

Use the scalar variables in the order **witness, parameter endpoint, neighbor
endpoint**. The genuine quadruple relation maps into the primal correspondence
curve of Raz–Sharir–de Zeeuw. Every genuine common neighbor therefore maps
injectively into the full complex intersection of two such curves. The two
quadruple relations may use different witnesses. The scalar superset may have
extra branches; this enlarges an upper bound and does not invalidate it.

For exclusion of the scalar group alternative, a converse is needed locally.
Choose one proper regular triple away from the projection and surface branch
loci, then choose coherent inverse branches in three disjoint curve
neighborhoods. The local scalar surface lifts to the proper-triple surface on
that one sheet. A local additive representation would give arbitrarily large
families with `m^2` proper collinear triples on `O(m)` points of this curve.
The cited subquadratic collinearity theorem rules this out for an irreducible
curve of degree at least four. Choosing unrelated preimages would not justify
this step.

With the group alternative excluded, the primal popularity theorem supplies
an algebraic exceptional set of parameter pairs. Outside it, a curve has at
most `D^2` components and each component occurs in at most `D^4` allowed
parameter curves. Thus at most `D^6` parameter pairs can share a component;
otherwise the two curves have at most `D^4` intersection points. Distinct
parameter pairs remain distinct even when their curve shapes coincide. Self
is included. These are precisely the conventions of the catalog H1.

Set `M = D0^6 = 64*d^18`. A uniformly bounded-degree parameter exception
meets the scalar grid in at most `K(d)*n` pairs. Choose
`N ≥ max(1, ceil(K(d)/eta), ceil(d^4/eta))`. This gives the required
`eta*n^2` exceptional-pair budget. In the real-irreducible but nonabsolute
case, conjugate factors and Bézout bound the real zero set by `d^2` points;
deleting all its at most `d^4` pairs satisfies the same budget.

The constants are chosen before the curve and finite set. The scalar
projection may depend on that set, but its degree bounds do not. No dual
exceptional-neighbor deletion is needed: the original full `S × S` remains
the common-neighbor universe. The formalization audit's warning about omitted
genericity exceptions is therefore resolved by global proper-triple coverage,
not by assuming a finite input set is generic.

## What is still required for Lean admission

The bounded pinned-Mathlib audit found useful foundations for finite fibers,
irreducible images, permutation actions, and polynomial bounds. It did not
find the complete sectional-monodromy theorem, the required quantitative
algebraic-image/intersection package, the RSZ popularity theorem, or the
proper-collinearity classification. Absence in this bounded audit is not a
claim that no external Lean library contains them.

Those are substantial formalization obligations. Writing their statements as
unproved assumptions would not complete H1, and the ordinary argument must
not be reported as kernel verified. The previous abstract block countermodel
also remains separate: it refutes an abstract route based only on weaker
counting conditions and does not geometrically refute H1.

## Primary sources and provenance

- Borys Kadets, *Sectional monodromy groups of projective curves*,
  [arXiv:1809.07293v4](https://arxiv.org/pdf/1809.07293), Proposition 1.1,
  Lemma 2.1 and Remark 3.5. The independent review also checked the
  characteristic-seven corrigendum's scope.
- Raz, Sharir and de Zeeuw, *Polynomials vanishing on Cartesian products:
  The Elekes–Szabó Theorem revisited*,
  [arXiv:1504.05012v1](https://arxiv.org/pdf/1504.05012v1), Proposition 2.5,
  Definition 2.7, Theorem 6.1, Corollary 6.2 and Appendix A.
- Geometric review: `ready_proof_handoffs`; exact-transfer review:
  `eligible_sequence_target`; formal-library audit: `eligible_algebra_target`.
  This synthesis reconciles those three reports without changing their
  original verdicts or attributing Lean verification to them.

Catalog claims, new proof PRs, accepted catalog results, and leaderboard
points from this review: **zero**.
