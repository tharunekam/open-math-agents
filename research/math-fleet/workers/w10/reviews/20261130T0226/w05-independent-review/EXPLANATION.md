# Independent review of the w05 obstruction and curve cover

**Verdict: ordinary mathematical pass, with explicit scope limits and minor budget/type clarifications.** No blocking mathematical gap was found in the abstract obstruction or in the implication from the stated uniform popularity hypothesis to H1. The popularity hypothesis itself is not proved.

The reviewed source is commit **019ccd192f87b709a42638293553764d52ee88f9**, Git blob **974f802fee9807453da28348b5b48a706fcc364c**, SHA256 **929b9c92d9630059a7932b546b05d49b7e36fab962c33527079916847261dd4e**. The exact target reduction was independently retrieved at blob **b2be563e833e0ab1756ce8efc9a33f92f3b3a287**.

## 1. What the original countermodel proves

The exact H1 statement counts partners in Good but counts their common neighbors in the full untrimmed S². It also counts the vertex itself as a possible partner. These details are essential.

For even k, n=k³ makes both index ranges even. The cell involution is well-defined and has no fixed cell. After isolating diagonal vertices, every cell has k or k−1 vertices and its full neighbor set is exactly its paired cell. Different cells have disjoint neighbor sets. This proves symmetry, looplessness, diagonal isolation, degree≤k, and the claimed row bounds.

A cell retaining more than M good vertices violates the partner condition whenever k−1>M: every retained vertex has more than M good partners, all sharing the same untrimmed neighbor set. Thus

\[
|Good|\le M n^2/k+n.
\]

For every proposed M,N, choose sufficiently large even k≥4(M+1) with k³≥N. Then this upper bound is below n²/2. Deleting at most half the vertices cannot make the H1-shaped partner condition hold. Meanwhile the normalized total incidence and row overlap are bounded respectively by 1/k² and (k−1)/k², which tend to zero.

This refutes an **abstract implication from the listed aggregate bounds and elementary graph restrictions**. It does not refute geometric H1. The original construction need not preserve every additional collinearity symmetry or four-endpoint distinctness, and supplies no planar or bounded-degree-curve realization. The source states this boundary correctly.

## 2. A stronger symmetric abstract construction

A stronger independently derived version avoids those additional elementary symmetry objections. Let I=Fin r×Bool, let flip change the Bool coordinate, and set S=I×Fin k, so n=2rk. A cell is indexed by (i,j)∈I² and contains k² vertices. It is active when the Fin r coordinates of i and j differ.

Join each active cell completely to the cell indexed by (flip i,flip j); all other vertices are isolated. Every edge has four distinct endpoint labels, because their four blocks are distinct. The relation is invariant under reversing an edge, simultaneously swapping the two coordinates, and swapping the endpoints of either defining line.

There are 4r(r−1) active cells and 4rk² inactive vertices. If M<k², the same cell argument gives the exact finite bound

\[
|Good|\le4r(r-1)M+4rk^2.
\]

Both shared-coordinate overlap rows, excluding self, are at most (k−1)k². Degree is at most k² and directed incidence at most n²k².

Take r=k³. Then n=2k⁴, the row/n ratio is at most 1/(2k), and the incidence/n³ ratio is at most 1/(2k²). For every fixed M and N, sufficiently large k≥max(2(M+1),N+2) gives n≥N and

\[
|Good|/n^2\le M/k^2+1/k^3<1/2.
\]

This strengthens the abstract obstruction. It still supplies no collinearity witnesses, planar realization or catalog refutation. Any Lean certificate for it must be recorded as separate research with its own exact source and verification evidence.

## 3. The curve-cover argument

The nonabsolute case is valid. Real irreducibility and complex reducibility give a conjugate pair of distinct complex factors. Every real zero is common to both, so the loose bound |S|≤d² suffices. Consequently |S²|≤d⁴ can be discarded uniformly for large n.

For absolutely irreducible C, X=C×C is an irreducible surface of degree≤d². The homogeneous cross-product construction has coordinate degree≤2, hence H_v has degree≤2d. Every genuine neighbor is covered.

The nonvanishing argument works: choose x outside line ab, then choose y outside the finitely many lines from b through C∩line(a,x), and outside the parallel line. Their intersection is finite and outside C. Thus H_v is not identically zero on X.

The proper hypersurface section is empty or pure one-dimensional. Its degree is at most D=2d³. Removing closed degeneracy loci and closing the open remainder retains entire components meeting that open set, so it preserves the degree bound and all genuine neighbors. On the open part, each fixed-coordinate fiber has at most d² points. A retained component cannot have constant projection, since its dense nonempty open subset would then be finite.

These uses of product irreducibility, hypersurface dimension, degree and generalized Bézout agree with the elementary facts collected in the [primary paper’s appendix](https://arxiv.org/pdf/1504.05012).

## 4. The conditional popularity implication and constants

If C_v and C_w share no component, they have at most D² common points. Therefore any partner with more than M≥D² genuine common neighbors must share a component. There are at most D components of C_v. If each belongs to at most L good **parameter-indexed** curves, the partner count is at most DL, including self. Distinct parameters defining the same curve must count separately.

Round K,L up to nonnegative integers. With a uniform exceptional-set bound K(d)n, set

\[
M=\max(1,D^2,DL),\qquad
N\ge\max\left(1,\left\lceil\frac{K+1}{\eta}\right\rceil,
\left\lceil\frac{d^4}{\eta}\right\rceil\right).
\]

This deliberately loose N handles both the linear exception-plus-diagonal budget and the nonabsolute bounded-size case. All constants remain uniform in F,S,n.

The source’s alternative phrase allowing an exception set to spend the exact ηn² budget needs one clarification: include diagonals in that budget, reserve part of it, or leave the isolated diagonal vertices good. One cannot spend the full budget and then silently add n diagonal exceptions.

## 5. What remains unproved

The source identifies the actual missing theorem correctly: a uniform parameter-multiplicity popularity exclusion for the trimmed collinearity correspondence on C×C, with a valid classification transfer through any elimination factors and branches.

[Proposition2.5 and Definition2.7 of Raz–Sharir–de Zeeuw](https://arxiv.org/pdf/1504.05012) explain the relevant scalar mechanism and multiplicity requirement; they do not directly establish this new family’s hypothesis. [Elekes–Szabó Theorem4.1 concerns triple-line rigidity, while Theorem4.3 concerns quadruple lines](https://link.springer.com/article/10.1007/s00454-023-00556-3). Neither directly states H1’s uniform partner conclusion.

The checked helper certificates remain reusable, but further counting-only formalization has no established route to H1. No exact catalog statement, parent problem, or new Lean theorem is certified by this ordinary review. No eligibility/claim refresh, remote mutation or unchanged-helper compilation was performed.
