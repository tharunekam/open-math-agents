# Independent review: symmetric block countermodel

Reviewer: `eligible_sequence_target`. This review is independent of the certificate authors.

## Final disposition: independent acceptance

**PASS: independent mathematical review, complete frozen-source review, original-statement guards, and a separate Lean kernel/axiom run.** There are no outstanding objections within the stated abstract scope.

The exact accepted source is `block-countermodel/SymmetricBlockCountermodel.lean`, 20,226 bytes, SHA256 `69d015330a6a4dd2e1b1d1fcdf26329fd904118eb6eb81de72adeabae2289f21`. This reviewer did not edit it. The independent audit contains those exact bytes as an unchanged prefix, followed by 15 reviewer-written, root-qualified statement guards. Its first actual Lean invocation exited zero at `2026-11-30T02:59:06.533770+00:00`, under the common shared runtime lock with `LEAN_NUM_THREADS=1`. No errors or warnings were reported.

The source hash, audit hash, and exact-prefix equality were checked before and after the run. The audit SHA256 is `d5ca945236e1ade143767fc08079a332cd648ed41a8a129d2aabdb01e6cf5647`; the log SHA256 is `66780d3ba5e3675ca51cd65dbe0ef784410de3e2394e4e4a6260aaa42207efba`. Every guard's axiom report contains only a subset of `propext`, `Classical.choice`, and `Quot.sound`.

The intended result is an abstract counterexample to deriving a uniform bounded-popularity conclusion from small overlap rows, small total incidence, and elementary symmetries. It is not a counterexample to the geometric Erdős 101 statement, and does not close a catalog obligation.

## Geometric semantics checked

The exact comparison target is `OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2.H1` in `reductions/Erdos101.erdos_101.R1.H2.R1.H1.R2.lean`, pinned by Git blob `b2be563e833e0ab1756ce8efc9a33f92f3b3a287` and SHA256 `04419cf4e0939b768258969e6ea2296e7c99c3cdc57ff3a40d929cfc95c7e0ea`. The local source was read directly.

Its surviving partner set is `Good`; its common-neighbor domain is the full `S × S`. The partner itself is included: the filter has no `v' ≠ v` clause. These two choices are essential to the proposed bound.

The geometric relation connects the lines through `(v.1,u.1)` and `(v.2,u.2)`. Thus the relevant transformations are exchanging the endpoints of either line, exchanging the two lines, and consequently exchanging `v` and `u`. Reversing only `v` is not one of these transformations and need not preserve the relation.

## Independent finite argument

Let `I = Fin r × Bool`, let `τ` flip the Boolean coordinate, let `S = I × Fin k`, and let `V = S × S`. For `v = (a,b)`, its cell is the pair of labels of `a,b`. A cell is active when the underlying `Fin r` indices differ. Put an edge from `v` to `u` precisely when `v` is active and the cell of `u` is the componentwise `τ`-image of the cell of `v`.

The label involution has no fixed point. It preserves each base index, and its componentwise action preserves activity. Every cell has `k²` vertices. There are `4r(r−1)` active cells and `4r` inactive cells, so the inactive part contains `4rk²` vertices. These counts also hold for `r=0` with natural-number subtraction.

For active `v`, its full neighborhood is exactly the opposite cell and has `k²` vertices. For inactive `v`, its neighborhood is empty. Because the cell involution is injective, two vertices have `k²` common neighbors exactly when they lie in the same active cell, and otherwise have zero common neighbors.

Assume `M < k²` and every `v ∈ Good` has at most `M` partners in `Good` whose full common-neighbor count exceeds `M`. Every nonempty active cell can contain at most `M` good vertices: choose a good vertex in that cell, and every good vertex in the same cell, including itself, is a counted partner. Summing the active-cell capacities and allowing every inactive vertex gives

`|Good| ≤ 4r(r−1)M + 4rk²`.

There is no circular use of a bound on the good-neighbor domain: all common neighbors here are counted in `V`, before deleting `Bad`.

## Symmetries and endpoints

Write `v=(a,b)` and `u=(c,d)`. An edge requires the labels of `c,d` to be the flipped labels of `a,b`, respectively, with different base indices for `a,b`.

- Exchanging `a,c` preserves the edge by the involution law and preservation of base indices.
- Exchanging `b,d` separately preserves the edge for the same reason.
- Exchanging the two lines, namely replacing `(v,u)` by `((b,a),(d,c))`, preserves the edge by symmetry of inequality.
- Exchanging `v,u` is the composition of the two within-line swaps, so the relation is symmetric.
- The Boolean flip separates `a,c` and `b,d`. Different base indices separate every endpoint from either endpoint on the other line. Hence all six pairwise endpoint inequalities hold, the relation is loopless, and diagonal vertices are isolated.

## Row, incidence, and scaling bounds

For an active vertex, the overlap row over same-first-coordinate partners with different second coordinate is exactly `(k−1)k²`. The same holds with the coordinates exchanged. If the identical partner is included, the row is `k³`. Thus either convention gives a row bound of `k³`; the exact formal convention must be recorded when reviewing the source.

The directed incidence total is exactly `4r(r−1)k⁴`, since there are `4r(r−1)k²` active vertices, each of degree `k²`.

For `r=k³` and `k>0`, put `n=|S|=2k⁴`. The preceding formulas imply

- `row/n ≤ 1/(2k)`;
- `incidences/n³ ≤ 1/(2k²)`;
- `|Good|/n² ≤ M/k² + 1/k³`.

For `k ≥ max(2(M+1),N+2)`, one has `k≥2`, `M≤k/2`, and `n≥k≥N`. Therefore

`|Good|/n² ≤ 1/(2k) + 1/k³ ≤ 1/4 + 1/8 = 3/8 < 1/2`.

If `Bad⊆V` contains at most half of `V`, its complement has at least half of `V`, contradicting the last strict bound. The fixed-`M`, arbitrary-`N` quantifier pattern is therefore correct. The ratios also tend to zero along the family, but an asymptotic Lean theorem must not be claimed unless actually present in the certificate.

## Generic counting dependency: source review completed

The frozen supporting file `block-countermodel/GenericPopularityBound.lean` was independently read. Its SHA256 is `fee24e618b0ef7c4a9a450b459469c7c5f83de027e16e8f03c48b17934704879`, recomputed by this reviewer and equal to the author's metadata. The theorem `Research.BlockCountermodel.card_le_active_cells_mul_add_inactive` has exactly the required full-vertex neighbor domain and self-inclusive partner filter. Its hypotheses suffice for its conclusion, and its active-fiber argument, partition of `Good`, and inactive-vertex bound match the ordinary argument above.

The author's recorded Lean 4.33.1 check exited zero, with no reported errors or warnings and only `propext`, `Classical.choice`, and `Quot.sound` in the axiom report. The log SHA256 independently matches `da0c6ec7f171aebb19b3b75279e043467364437a253cbdd3217bda34a3df8b41`. No standalone helper recheck was run by this reviewer; the final independent invocation checks its integrated form in the complete certificate. The helper makes no symmetry or geometry assumption and is not itself the full countermodel certificate.

## Numerical dependency: source review completed

The root-authored `block-countermodel/ParameterBounds.lean` was independently read at SHA256 `2e557e98d24927f9cc70a1fa054c74d1379454ec167d11f2e480339f31de0097`. Its recorded check `parameter-bounds-check.json` reports exit zero. No standalone recheck was run; the final independent invocation checks its integrated form in the complete certificate.

`Research.BlockCountermodel.packing_lt_half` correctly proves `2*g < (2*r*k)^2` from `4*M < k^2`, `4 ≤ r`, and the proposed packing bound on `g`. It bounds the active contribution strictly below `r²k²` and the inactive contribution by `r²k²`, so strictness is preserved.

`Research.BlockCountermodel.obstruction_parameters` constructs `k = 2*(M+1)+N+2`, which satisfies the proposed lower bound by the maximum. Its existential conclusion includes `k≥2`, both needed threshold inequalities, `r=k³`, `n=2rk`, `r≥4`, `n≥N`, and the universal implication for every candidate good-cardinality `g`. This is sufficient for the later half-trimming contradiction. It does not assert a quantitative epsilon statement or an analytic limit.

## Final certificate and statement guards

The complete frozen source has 510 lines and imports only `Mathlib`. Direct source review and a token scan found no placeholders, new axioms, unsafe code, native decision procedures, or metaprogramming declarations. The generic packing theorem and numerical lemmas are integrated in the self-contained source; the independent kernel run checks their actual integrated forms as dependencies of the final guards. The unchanged standalone helper files were not compiled again.

The 15 assertions in `IndependentGuards.appendix.lean` independently spell out the intended types and invoke the public theorems through `_root_.Research.BlockCountermodel` names. They check:

- the relation on the primitive point type `((Fin r × Bool) × Fin k)`;
- graph symmetry, simultaneous line exchange, and both separate within-line endpoint swaps;
- all six pairwise endpoint inequalities;
- the point and vertex cardinalities on their primitive product types;
- the common-neighbor formula with a full-universe filter and the active-cell condition expanded;
- both row definitions with the common-neighbor filters expanded;
- the finite Good-cardinality bound with the self-inclusive partner filter expanded;
- `no_half_trimming` with the complement and partner filters expanded;
- the two row bounds and directed-incidence bound;
- the complete original statement of `arbitrarily_large_obstruction`.

The final theorem proves the stated finite family for every `M,N`, including `k≥N`, `n≥N`, exact cardinalities, scaled aggregate bounds, the Good packing bound and strict half-density, and failure of every deletion of at most half the vertex universe. Its witness construction uses the numerical lemma at `M+N²`, so the explicit final choice is `k=2*(M+N²+1)+N+2`. No desired popularity conclusion or Good-cardinality bound is assumed without being proved.

The formal row definitions include self and their exact values are certified. The formal directed-incidence result is the sufficient upper bound `(2rk)²k²`; the sharper exact incidence formula in the independent ordinary argument above is not itself a theorem in this certificate. The normalized statements are encoded as natural-number inequalities, together with arbitrarily large `k`; no real-analysis limit theorem is claimed.

Artifacts in this review directory:

- `REVIEW.json`: machine-readable disposition and scope.
- `IndependentGuards.appendix.lean`: reviewer-written assertions.
- `SymmetricBlockCountermodelIndependentAudit.lean`: exact source prefix plus assertions.
- `independent-kernel-check.json`: invocation, timing, hashes, guard and axiom evidence.
- `independent-kernel-check.log`: actual independent Lean output.

This acceptance establishes an abstract finite research certificate. It does not establish planar realization, irreducible-curve hypotheses, geometric H1, a completed catalog problem, an official upstream verification, or upstream acceptance. No external claim, submission, timer change, runtime build, or dependency download was made by this reviewer.

## Sources

- Pinned geometric H1 source listed above.
- Worker w05 research review at `progress/continue-20261130T0226/ready-handoffs/w05-REVIEW.md`, originating from commit `019ccd192f87b709a42638293553764d52ee88f9`. Its older block construction is motivation only; the argument above independently checks the new symmetric model.
