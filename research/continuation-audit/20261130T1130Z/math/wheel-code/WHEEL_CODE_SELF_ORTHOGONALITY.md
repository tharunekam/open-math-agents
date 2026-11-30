# Wheel propagation forces a self-orthogonal exceptional code

## Result and scope

Assume that the redistributed 37-point inventory is realized by the circumradii of a planar point set with no three points collinear and no four points concyclic, with 29 all-even saturated apices and eight exceptional apices. At every apex, assume that every nontrivial radius-link component is an even cycle or a two-edge path, and that there are exactly eighteen two-edge path components in total. These hypotheses hold for either of the two proposed local groupings in the frozen binary-label packet **if that grouping is globally realized**. A list of individual graphs or scalar counts does not supply this premise.

Let W be the binary span of all even-cycle vertex supports, and let H be the even-weight subspace of W-perpendicular. The earlier geometric rank argument and endpoint argument give

\[
H\subseteq\mathbb F_2^B,\qquad |B|=8,\qquad
\dim H=36-\dim W\in\{2,3,4\},\qquad d(H)\ge4.
\]

The additional consequence of **consistent triple colors** proved here is

\[
\boxed{H\subseteq H^\perp.} \tag{1}
\]

Thus the two-bit nonzero color multiplicities `(1,3,3)` are impossible. If the cycle-support rank is 32 or 33, the pattern `(2,2,4)` is also impossible: every nonzero exceptional codeword then has weight 4 or 8. The other patterns and the ranks themselves are not excluded by this result.

This is an ordinary combinatorial proof applied conditionally to the proposed radius inventory. It does not prove the registered Erdős827 H3, exclude all inventories, or construct a GP37 configuration.

## 1. Definitions that use one consistent triple coloring

Write V for the 37 points. For a radius/color R, let F_R consist of the unordered triples of that color. The link L_a(R) has vertices V minus a and edge uv exactly when {a,u,v} belongs to F_R. Consequently the same triangle appears consistently in its three links. The link-component hypothesis in this note implies that every pair has degree at most two within F_R.

A pair uv is an R-boundary pair if it belongs to exactly one triangle of F_R. Its degree is the degree of u in L_v(R), equivalently the degree of v in L_u(R). The terminology refers to this combinatorial degree only.

Define the nonnegative integer matrix I by

\[
I_{av}=\#\{\text{two-edge path components in }L_a(R),\text{ over all }R,
\text{ whose middle vertex is }v\}.
\]

In particular I_aa=0. Different radii or different path components are counted separately. We reduce I modulo two only when multiplying binary vectors.

For a link cycle C in L_v(R), call it a boundary cycle if every consecutive pair on its rim is an R-boundary pair. The corresponding triangles {v,x_i,x_(i+1)} form a wheel, whose center v is outside its rim.

## 2. Boundary pairs propagate around a wheel

**Lemma.** Under the hypothesis that all nontrivial link components are cycles or two-edge paths, a two-edge path in L_a(R) with middle v corresponds to a boundary cycle in L_v(R) containing a. Conversely every incidence of a rim vertex a in a boundary cycle centered at v produces exactly that two-edge path in L_a(R).

**Proof.** Let the path in L_a(R) have endpoints u,w and middle v. The triangles {a,u,v} and {a,v,w} are distinct. Since u,w are path endpoints, the pairs au,aw are R-boundary pairs.

Consider the edge au of L_v(R). In L_u(R), the edge av has endpoint a, because au has R-degree one. Its component cannot be a cycle. It cannot be an isolated edge either, because isolated edges are excluded by the component hypothesis. It is therefore a two-edge path with middle v. Its other endpoint z is distinct from a,u,v. Hence uz is another R-boundary pair, and u has precisely the two neighbors a,z in L_v(R).

This propagation applies at each endpoint of each boundary edge in L_v(R). Every vertex in the component containing au has degree two, and every edge reached is a boundary pair. Finiteness and simplicity therefore make the entire component a simple cycle, with every rim pair boundary. No assumption about its cyclic length was needed for this propagation.

Conversely, if u,a,w are consecutive on a boundary cycle of L_v(R), the edges uv and vw lie in L_a(R). The R-degrees of au and aw are one, so u,w are endpoints in L_a(R); the R-degree of av is two, so v has exactly these two neighbors there. This is the required entire two-edge path component.

The correspondence is unique at fixed a,v,R: a vertex lies in at most one component of a fixed link. Summing over all colors preserves multiplicities. ∎

One can also see directly why a triangle cannot have two boundary pairs: in the link of their shared vertex, it would be an isolated edge. This exclusion is essential; the lemma is not asserted for arbitrary radius inventories containing isolated edges or longer path components.

The exact column identity over the integers is

\[
I_{\cdot v}=\sum_{R}\sum_{\substack{C\text{ boundary cycle}\\C\subset L_v(R)}}1_C. \tag{2}
\]

All these cycles are even in the present inventory. Thus every column of I, reduced modulo two, belongs to W. For every h in H,

\[
h^T I=0. \tag{3}
\]

Only boundary cycles enter (2). A link cycle need not be a boundary cycle, and this proof does not replace the right side by all cycles.

## 3. Endpoint parity gives the opposing matrix identity

At a fixed apex a, all the radius links partition the edges of K36. Every completion vertex v has total degree 35. Cycles and path middles contribute even degree, so the number of path-endpoint occurrences at v is odd. Eighteen two-edge paths have exactly 36 endpoints in total. Since there are 36 completion vertices, each is an endpoint exactly once.

Let C_av count all cycle components in links at a containing v. Degree counting gives the integer identity

\[
2C_{av}+2I_{av}+1=35,
\qquad C_{av}+I_{av}=17 \quad(a\ne v). \tag{4}
\]

For h in H, the sum of h over each even cycle is zero modulo two. Therefore

\[
\sum_{v\ne a}I_{av}h_v
=\sum_{v\ne a}(17-C_{av})h_v
=\sum_{v\ne a}h_v=h_a.
\]

The last equality uses the even total weight of h. This proves

\[
Ih=h. \tag{5}
\]

For any h,g in H, equations (3) and (5) now give

\[
h\cdot g=h^T(Ig)=(h^TI)g=0,
\]

which proves (1). Equivalently, H is contained in W as well as in W-perpendicular.

The argument uses the actual common triple coloring in (2); separately chosen link partitions need not satisfy that identity. It applies unchanged to the four path-bearing fibers of the original profile and to the eighteen path-bearing fibers of the regrouped profile.

## 4. Exact consequences for eight exceptional positions

For two independent codewords f,g, let n10,n01,n11 count their three nonzero two-bit labels. Then f dot g equals n11 modulo two. The old distance/evenness conditions already imply that all three counts have the same parity. Self-orthogonality therefore makes all three even. Of the former four possibilities, precisely

\[
\boxed{(2,2,2),\ (0,4,4),\ (2,2,4)} \tag{6}
\]

remain, up to permuting nonzero labels. The pattern `(1,3,3)` is excluded.

**Weight-six lemma.** An even, self-orthogonal binary code of length eight and minimum distance at least four that contains a weight-six word has dimension at most two.

**Proof.** Let S be the six-element support of h and T its two-element complement. The weight-eight word cannot be in the code, since its sum with h has weight two. In each nonzero coset modulo the span of h, a representative g of weight four can be chosen. Indeed, another weight-six word intersects S in four positions by orthogonality, and adding h gives weight four. A weight-four word intersects S in exactly two positions: an intersection of four would make its sum with h have weight two. Thus every such representative consists of T together with a two-element subset U of S.

If the dimension were at least three, choose independent coset representatives g1,g2. Their two-element subsets U1,U2 are distinct. Orthogonality says that their intersection has even size, so they are disjoint. But h+g1+g2 then has support S minus (U1 union U2), of size two, a contradiction. ∎

Consequently:

| Rank of W | Dimension of H | Possible nonzero weights in H | Possible two-bit inventories |
|---|---:|---|---|
| 32 | 4 | 4,8 | `(2,2,2)`, `(0,4,4)` |
| 33 | 3 | 4, possibly8 | `(2,2,2)`, `(0,4,4)` |
| 34 | 2 | 4,6,8 subject to the code conditions | All three in (6) |

For dimension four, H is self-dual in the eight exceptional coordinates. Since every word is even, the all-eight word belongs to H. Its other fourteen nonzero words have weight four. For dimension three, the seven nonzero words are either all weight four, or six have weight four and one has weight eight.

## 5. What remains possible at the proved algebraic level

The new matrix identities themselves do not exclude ranks32 or33. The checker constructs a binary matrix I with zero diagonal and even row/column sums, whose columns lie in W and whose restriction to H is the identity, for explicit rank32 and rank33 spaces containing all29 full-fan support rows. The construction uses the extended Hamming code on B, or a dimension-three subcode, and an explicit eight-by-eight projection matrix.

This is a **binary matrix witness only**. Its entries are parities, not the integer path counts; it supplies neither the prescribed cycle-length decomposition nor an actual complete triple coloring or GP37 realization. It establishes the precise limitation that equations (2)–(5), after discarding the actual cycle decomposition and integer counts, still permit those ranks. Additional restrictions must retain more of that structure.

## 6. Exact sanity checks and provenance

Run `python verify_wheel_code.py`. The short standard-library checker:

- Checks the column correspondence on every three-uniform hypergraph on five labeled vertices whose nonempty links have only cycle or two-edge-path components. Odd cycles are permitted in this local check because the propagation lemma itself does not require evenness.
- Checks explicit even wheels of lengths6,10,12,36, multiple wheels at one center, and a seven-vertex closed triangular torus with cycle links and no boundary pairs. The last example checks that boundary cycles are not silently equated with all cycles.
- Enumerates even self-orthogonal length-eight codes of minimum distance4: there are665 of dimension2,345 of dimension3, and30 of dimension4. Their weight distributions verify the stated coding consequences.
- Checks the explicit binary matrix witnesses, including full-fan rows, H orthogonality, zero diagonal, even row/column parity, and I h=h.

These checks support the self-contained proof; they are not Lean acceptance or a geometric realization claim. The antecedent rank and distance statements come from the frozen `binary-labels/BINARY_LABEL_ASSESSMENT.md` and `parity-fans/SATURATED_FAN_PARITY_CONSTRAINT.md`; their exact hashes are bound in the new author manifest. No frozen parent packet is changed.
