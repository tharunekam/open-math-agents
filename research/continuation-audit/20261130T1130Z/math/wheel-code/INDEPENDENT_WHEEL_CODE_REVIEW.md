# Independent review of wheel propagation and exceptional-code orthogonality

**PASS for the frozen conditional theorem, its coding consequences, and its
stated limitations.** An actual common coloring of triples with the specified
link components forces the even exceptional code to be self-orthogonal.
This excludes the two-bit pattern `(1,3,3)`. At cycle-support ranks 32 and 33,
the weight-six argument also excludes `(2,2,4)`.

The remaining patterns and ranks are not excluded. The author's two matrix
examples satisfy the listed binary conditions only; they do not realize
integer middle-incidence counts, the prescribed cycle lengths, a complete
triple coloring, or a GP37 configuration. H3 remains open.

## 1. Source binding and independence

The author note is `WHEEL_CODE_SELF_ORTHOGONALITY.md`, SHA256
`8f56d01ac80c4ad29e467da7481c7e8bcea4460c2b0a08c545cf4aa0a22a0194`.
The adjacent receipt binds all four author files, both frozen parent notes,
and both prior independent review receipts. All frozen author and parent
bytes are unchanged.

The new checker imports and executes no author implementation. It rebuilds
pair-degree and link adjacency matrices from the triangle lists, enumerates
each even binary subspace once through a canonical reduced-row-echelon basis,
and checks the displayed matrix examples by explicit tuple-vector operations.
The proof review below establishes the universal statements. The finite
replay supplies bounded sanity checks and verifies the certificate data.

## 2. The common coloring and the boundary-wheel correspondence

Fix one color `R` and its set of unordered triangles `F_R`. The link at `a`
contains `uv` precisely when `auv` is a triangle of that one set. This
consistency is necessary: choosing the links independently would not justify
moving a triangle from one link to another.

The number of triangles containing a pair `uv` equals the degree of `u` in
the link at `v`, and the degree of `v` in the link at `u`. It is at most two
under the cycle/two-edge-path hypothesis. A boundary pair has degree one.
The condition that every nontrivial link component is a cycle or a two-edge
path excludes isolated edges and longer paths; isolated vertices cause no
problem.

Suppose the link at `a` has the two-edge path `u-v-w`. Since `u,w` are its
endpoints, the pairs `au,aw` are boundary pairs. The triangle `auv` creates
edge `av` in the link at `u`, where `a` has degree one. Its component must
be a two-edge path. Consequently its middle is `v`, and its other endpoint
is a new vertex `z`, different from `a,u,v`.

The triangle `uvz` now creates edge `uz` in the link at `v`. In that link,
`u` has exactly the two neighbors `a,z`, and both rim pairs `au,uz` are
boundary pairs. The same reasoning propagates from each reached boundary
rim edge. The middle remains the original vertex `v` at every step. It
cannot change to a different center, because the adjacent link component
has exactly two edges and its first endpoint has degree one.

Every reached rim vertex has degree two and every reached rim edge is a
boundary pair. In a finite simple graph the connected component is therefore
an entire cycle. This proves existence of the boundary wheel centered at
`v`. The local propagation argument permits odd cycles; evenness is needed
later when their supports are placed in `W`.

Conversely, for consecutive rim vertices `u,a,w` of a boundary cycle in
the link at `v`, the two triangles create `u-v-w` in the link at `a`.
The boundary degrees of `au,aw` make `u,w` endpoints, and the cycle degree
of `a` in the link at `v` makes `v` have degree two. Thus this is the whole
two-edge path component. A vertex belongs to only one component of a fixed
link, so the correspondence is unique for each `(a,v,R)`.

It follows over the integers, preserving multiplicities across colors, that

\[
I_{\cdot v}=\sum_{R}\sum_{C\text{ a boundary cycle in }L_v(R)}1_C.
\]

Only boundary cycles appear in this identity. In the present inventory
they are even, so every column of `I` belongs to `W` after reduction modulo
two. Every vector `h` in `H` therefore satisfies `h^T I = 0`.

No geometric rigidity beyond the frozen rank input is used in this
propagation. In particular, a wheel here is an abstract triangle star
specified by the common color; the proof does not assume a concentric
incircle, conic, convex ordering, or a geometric wheel realization.

## 3. Endpoint counting and the self-orthogonality conclusion

At an apex, the links over all colors must partition every edge of `K36`.
Hence a completion vertex has total degree 35. Its cycle memberships and
path-middle memberships contribute even degree. Its endpoint count is odd.
There are exactly eighteen two-edge paths, hence exactly 36 endpoint
occurrences; each completion vertex is therefore an endpoint once.

For distinct `a,v`, let `C_av` count all cycle components at `a` that contain
`v`. Then

\[
2C_{av}+2I_{av}+1=35,
\qquad C_{av}+I_{av}=17.
\]

For `h` in `H`, every even cycle has zero sum of `h` on its support. Summing
the preceding relation over completion vertices gives

\[
(Ih)_a=\sum_{v\ne a}(17-C_{av})h_v
=\sum_{v\ne a}h_v=h_a.
\]

The final equality uses the even total weight of `h`; the coefficient 17
is odd. Thus `Ih=h`. Combining this with the column relation gives, for
every `h,g` in `H`,

\[
h\cdot g=h^T(Ig)=(h^TI)g=0.
\]

This is self-orthogonality. In fact `Ig=g` and the column inclusion place
every `g` in `W`, so `H` lies in `W` and in its perpendicular space.

The universal argument needs a common complete triangle coloring, the
cycle/two-edge-path component restriction, and the exact count of eighteen
paths at each apex. It is valid for both proposed groupings of those paths.
The prior GP37 rank proof and the 29 all-even saturated apices supply the
additional fact that `H` is a length-eight code with dimension `36-r`
between two and four. The conclusion is conditional on those hypotheses;
the individual graph inventories do not establish them simultaneously.

## 4. Consequences for the exceptional code

For two independent words `f,g`, their intersection parity is the parity
of the count `n11`. Evenness of `f`, `g`, and `f+g` already makes the three
nonzero color counts have a common parity. Self-orthogonality forces this
parity to be even. Exactly `(1,3,3)` is removed from the four previous
patterns; `(2,2,2)`, `(0,4,4)`, and `(2,2,4)` survive this first condition.

The weight-six lemma is also valid. If `h` has six-element support `S`, its
two-element complement is `T`. The all-eight word cannot belong to the code,
since adding `h` would produce weight two. Every nonzero coset modulo the
span of `h` has a weight-four representative: if a representative has weight
six, its intersection with `S` is four, and adding `h` changes its weight to
four. A weight-four representative meets `S` in exactly two positions;
intersection four would again give a weight-two sum. It therefore has the
form `T union U`, with `U` a two-element subset of `S`.

If the code had dimension at least three, choose independent nonzero cosets
with such representatives. Their two subsets `U1,U2` are distinct, and
orthogonality forces them to be disjoint. The sum of the two representatives
and `h` then has support `S` minus their four-element union. This is a
forbidden weight-two word. A code containing a weight-six word thus has
dimension at most two.

Consequently ranks 32 and 33 allow only weights four and eight, and only
the two-bit patterns `(2,2,2)` and `(0,4,4)`. Rank 34 may still allow
`(2,2,4)`. At dimension four the code is self-dual on the eight exceptional
coordinates; its evenness places the all-eight word in it, leaving fourteen
nonzero words of weight four. At dimension three the weight distributions
are either seven weight-four words, or six weight-four words and the
all-eight word. These conclusions follow analytically, without relying on
the finite classification.

## 5. Independent bounded replays

The checker examines all 1,024 three-uniform hypergraphs on five labeled
vertices. It reconstructs each link using adjacency matrices rather than
the author's component implementation. Exactly 51 satisfy the local
component hypothesis, and each obeys the integer column identity.

It independently checks seven explicit fixtures: even wheels of lengths
6, 10, 12, and 36; two wheels sharing a center; two wheels sharing a rim
vertex; and the seven-vertex closed triangular torus. The torus has seven
cycle links and no boundary cycles or middle incidences. This verifies the
important distinction between boundary cycles and all link cycles. These
fixtures test the one-color lemma; none is asserted to be a complete GP37
coloring with the required inventory.

For the code calculation, append a parity coordinate to vectors in
`F2^7`. This is a linear bijection onto the even-weight hyperplane of
`F2^8`. Enumerating all canonical reduced-row-echelon bases therefore
visits each even subspace exactly once. The numbers examined at dimensions
1 through 4 are 127, 2,667, 11,811, and 11,811. Filtering for orthogonality
and minimum distance at least four yields:

| Dimension | Number of labeled codes | Nonzero weight distribution |
|---:|---:|---|
| 2 | 420 | Three words of weight 4 |
| 2 | 35 | Two words of weight 4, one of weight 8 |
| 2 | 210 | One word of weight 4, two of weight 6 |
| 3 | 240 | Seven words of weight 4 |
| 3 | 105 | Six words of weight 4, one of weight 8 |
| 4 | 30 | Fourteen words of weight 4, one of weight 8 |

These reproduce the author's totals `665,345,30` and every reported weight
distribution. This is an independent enumeration by unique subspaces,
rather than extension of previously accepted codes.

The eight-by-eight matrix in the author certificate has rank four and is
idempotent. Its image is the displayed extended Hamming code, and it acts
as the identity on that code. Extending it to 37 coordinates as specified
produces a matrix with zero diagonal and even row and column sums. Direct
matrix multiplication verifies every stated condition for both the
dimension-four code and the specified dimension-three subcode:

- all columns lie in the corresponding `W`;
- the matrix acts identically on `H` and is left-annihilated by `H`;
- all 29 independent full-fan support rows belong to `W`;
- the resulting ranks of `W` are 32 and 33.

These are binary witnesses. The review does not reinterpret their entries
as the integer matrix of eighteen path middles per apex, or their columns
as actual unions of the prescribed even cycles. The author correctly keeps
that additional realization problem open.

## 6. Portable reproduction and status

With the earlier packets in sibling directories, run:

```sh
python3 /path/to/wheel-code/independent_wheel_code_review.py
```

When the new packet is published separately, supply both roots:

```sh
python3 /path/to/new-packet/independent_wheel_code_review.py --packet /path/to/new-packet --frozen-root /path/to/prior-packet/math/erdos827
```

The checker uses only Python's standard library. The default mode compares
the deterministic receipt without writing. `--emit` writes only this
reviewer's receipt. Source hashes are checked before and after the bounded
replay. No author checker is imported or executed, and no earlier file is
modified.

The reviewed packet establishes a genuine additional necessary condition
from consistent triple colors. It leaves possible codes and binary ranks,
and does not close the global fan realization or geometric problem. No Lean
run or official catalogue acceptance is claimed by this review.
