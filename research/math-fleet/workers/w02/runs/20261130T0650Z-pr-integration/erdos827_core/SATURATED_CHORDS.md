# A common coordinate test for saturated chords

Let \(X\) be 37 distinct points in the complex plane, with no three collinear and no four concyclic. A chord \(\{a,b\}\) has 35 possible completing points. For each radius its completion class has size at most two. Call a chord *saturated* when its 35 completions split into 17 classes of size two and a single class of size one. The following necessary condition relates different chords through a single symmetric array computed from \(X\).

**Proposition.** Set

\[
p(z)=\prod_{a\in X}(z-a),\qquad u_a=\frac{p'(a)}{\overline{p'(a)}},\qquad
w_{ab}=\frac{a-b}{\overline{a-b}},\qquad
D_{ab}=\frac{w_{ab}}{u_a u_b}\quad(a\ne b).
\]

The array \(D\) is symmetric. If \(\{a,b\}\) is saturated with singleton completion \(c\), then \(D_{ac}=D_{bc}\). For any fixed chord, at most one point \(c\) satisfies this equality, regardless of saturation.

**Proof.** For \(x\notin\{a,b\}\), write \(q(x)=w_{ax}/w_{bx}\). This is the unit complex number for twice the directed angle from \(b-x\) to \(a-x\). Since \(\sin^2\theta=(2-q-q^{-1})/4\), the squared circumradius of \(a,b,x\) is

\[
 R(a,b,x)^2=\frac{|a-b|^2}{2-q(x)-q(x)^{-1}} .
\]

The denominator is positive by noncollinearity. For distinct \(x,y\), equality \(q(x)=q(y)\) would make the cross ratio \((a-x)(b-y)/((b-x)(a-y))\) real. The four points would be concyclic or collinear, contrary to general position. The formula now shows that \(x,y\) have equal circumradius exactly when \(q(x)q(y)=1\). This argument also covers a right angle. A completion with \(q=-1\) cannot have a distinct partner because such a partner would have the same \(q\).

The derivative product gives \(u_a=\prod_{x\ne a}w_{ax}\). As \(w_{ab}=w_{ba}\), cancellation yields

\[
\prod_{x\notin\{a,b\}}q(x)=u_a/u_b .
\]

At a saturated chord, the contributions of the 17 reciprocal pairs multiply to one. Its singleton therefore satisfies \(q(c)=u_a/u_b\), equivalent to \(D_{ac}=D_{bc}\). The injectivity of \(q\) gives uniqueness. \(\square\)

**Counting consequence.** For a candidate singleton \(c\), partition \(X\setminus\{c\}\) into blocks \(B(c,t)=\{a:D_{ac}=t\}\), omitting empty blocks. Every chord occurs in at most one block across the entire collection, and every saturated chord occurs in a block. If \(\delta\) is the ordered chord deficit of the registered reduction, then

\[
666-\delta/2
\ \le\ \sum_{c,t}\binom{|B(c,t)|}{2}\ \le\ 666.
\]

Indeed a chord with \(j\le17\) doubleton classes contributes \(34-2j\) to \(\delta\), so each unsaturated chord costs at least two. Now assume there is no rainbow five-set and the retained endpoint hypotheses hold. Write \(K\) for the number of vertex–radius pairs supporting at least 13 triangles through that vertex. When \(K=58\), the existing endpoint inequality gives \(\delta\le46\), hence the blocks cover at least 643 of the 666 distinct point-pairs. When \(\delta=0\), every pair occurs exactly once. A candidate supplied by this equation at an unsaturated chord need not imply saturation. A bound of 642 for the total under the **remaining geometric hypotheses** would therefore rule out \(K=58\). Larger \(K\) would still require attention.

The test has a useful implementation with punctured-set barycentric weights. Put \(p_c(z)=\prod_{a\ne c}(z-a)\). For \(a\ne c\), the complex number \((a-c)/(p'(a)p'(c))=1/(p_c'(a)p'(c))\) has phase divided by conjugate equal to \(D_{ac}\). Thus \(a,b\) lie in the same block at \(c\) exactly when \(p_c'(a)/p_c'(b)\) is real. Only the points of \(X\setminus\{c\}\) are needed to compute that partition. Exact rational coordinates allow this real-direction test by integer arithmetic.

This is an ordinary geometric corollary. Its hypotheses use real positions of all the points, a constraint absent from the scalar counting relaxation in the companion report. The estimate alone does not settle the registered H3 proposition. No Lean check or priority assessment is claimed.

The original chord deficit and exact general-position assumptions appear in the direct reduction, blob 1248d1e17e49d400e3e317b370a8e9fcf9a16a66. The endpoint bound comes from K58_ENDPOINT.md, blob d101daa35a079415a16189ddb685aacb44bb13c3. [Exact reduction](https://github.com/tharunekam/open-math-agents/blob/5f6ad4f06bff89441b747a758069a716ffaac40e/reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.lean) · [Endpoint argument](https://github.com/tharunekam/open-math-agents/blob/4a70269a65ca7e854b93d099f917d0bc956a30c7/research/erdos827-continuation/round3/shadow/K58_ENDPOINT.md)
