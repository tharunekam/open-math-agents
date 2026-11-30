# Finite color covers for triangle-free chromatic thresholds

Independent mathematical review of the w02 checkpoint `20261130T051825Z`, at worker snapshot `719c3fae0a23c0bd40618690a619f258349210d5`. The proof below establishes the proposed finite recurrence on paper for every integer \(k\ge2\). The published Lean guards cover some of its ingredients. The recurrence and the additional corollaries below have received a mathematical review only.

## Definitions and extension

Let \(h_k\) be the least order of a finite triangle-free simple graph of chromatic number \(k\). Write \([k]\) for a palette with \(k\) colors. For a graph \(F\) and a finite family of independent sets \(I_j\), a *cover* means that for each proper coloring \(c:V(F)\to[k]\) and each \(a\in[k]\), some \(j\) satisfies \([k]\setminus\{a\}\subseteq c(I_j)\). Write \(\tau(F,k)\) for the least size of such a family when one exists. All base graphs in the minima below are finite and triangle-free with \(\chi(F)=k\).

The extension \(X\) retains \(F\), adds one clone for each \(j\), and joins it to all of \(I_j\) and to a new apex. These are all the added edges. A triangle using a clone would require an edge inside its independent neighborhood in the base. The apex has independent neighbors. Thus \(X\) is triangle-free. For fixed base coloring \(c\) and apex color \(a\), one can color the clones precisely when each \(j\) has a color outside \(c(I_j)\cup\{a\}\). The clones make independent choices. Negating this condition with its two outer existential quantifiers gives exactly the cover condition. Finally, for \(k\ge1\) give all clones a fresh color and the apex any old color. Thus \(X\) has chromatic number exactly \(k+1\) if and only if the family covers.

## Existence and transport of minima

Let \(I_v=N_F(v)\) for every base vertex \(v\). Triangle-freeness gives independence. If the full extension admitted a proper \(k\)-coloring with apex color \(t\), recolor each base vertex of color \(t\) with its own clone’s color. The clones all avoid \(t\), the old \(t\)-class is independent, and when exactly one endpoint of a base edge is recolored its clone is adjacent to the other endpoint. The result is a proper base coloring omitting \(t\), contrary to \(\chi(F)=k\). This argument also proves the chromatic increase for arbitrary simple graphs of finite positive chromatic number, with no finiteness hypothesis on their vertex type. In particular for finite triangle-free \(F\) the family attains a feasible size \(|F|\) and \(1\le\tau(F,k)\le |F|\). The lower bound uses the existence of an optimal coloring and of a palette color, since an empty family has no witness.

Starting with the single isolated vertex and repeatedly taking the full extension gives finite triangle-free witnesses at every positive chromatic number. Consequently the sets defining \(h_k\), \(\tau(F,k)\), and \(B_k=\min_F (|F|+\tau(F,k))\) are nonempty subsets of the naturals. Each has an attained least element. This argument avoids reliance on an empty natural infimum. In Lean the existence proofs precede each use of `Nat.sInf_mem`.

If \(e:V(F)\simeq V(F')\) is a graph isomorphism and \(q:J\simeq\operatorname{Fin} m\), define \(I'_i=e[I_{q^{-1}(i)}]\). For a coloring \(c'\) pull back to \(c'\circ e\). A witness \((j,v)\) becomes \((q(j),e(v))\), and independence is preserved by the isomorphism. Applying inverse equivalences gives equality of minimum cover sizes across a graph isomorphism. Inserting the explicitly transported family is already sufficient to bound the minimum. The extension itself can likewise be transported to \(\operatorname{Fin}(|F|+m+1)\).

## Both extremal inequalities

Choose a base attaining \(B_k\) and a cover attaining its \(\tau\). The extension has order \(1+B_k\) and chromatic number \(k+1\), hence \(h_{k+1}\le1+B_k\).

Conversely choose an extremal graph \(H\) with \(|H|=h_{k+1}\), and any vertex \(x\). Such a vertex exists since \(\chi(H)=k+1>0\). The triangle-free graph \(H-x\) has chromatic number at most \(k+1\), and equality would contradict minimum order. Hence \(H-x\) is \(k\)-colorable. Set \(J=N_H(x)\), and let \(F=H-N_H[x]\) be induced outside the closed neighborhood. Restriction gives \(\chi(F)\le k\). If \(F\) were \((k-1)\)-colorable, color \(x\) with any old color and all of the independent set \(J\) with one fresh color. Here \(k\ge2\) ensures an old color exists, and \(x\) has no neighbor in \(F\). This would \(k\)-color \(H\), so \(\chi(F)=k\).

For each \(j\in J\), set \(I_j=N_H(j)\cap V(F)\). Each is independent. The extension \(X(F,I)\) is canonically isomorphic to \(H\), by sending originals and clones to themselves and the apex to \(x\). Since \(H\) has chromatic number \(k+1\), this is a cover and \(\tau(F,k)\le d_H(x)\). The partition gives

\[
1+B_k\ \le\ 1+|F|+\tau(F,k)\ \le\ 1+|F|+d_H(x)\ =\ |H|=h_{k+1}.
\]

The construction inequality forces equality throughout. In particular,

\[
h_{k+1}=1+\min_F\bigl(|F|+\tau(F,k)\bigr),\qquad
\tau(H-N_H[x],k)=d_H(x)
\]

for **every** vertex \(x\) of **every** extremal \(H\). Each such closed-neighborhood complement attains \(B_k\).

## Endpoints and degree bounds

At \(k=1\), the base has at least one vertex and is edgeless. One empty independent set is a cover, as the only apex color leaves no other colors to represent. A family of size zero fails the existential assertion. The right side of the proposed recurrence is therefore \(1+1+1=3\), whereas \(h_2=2\) is attained by \(K_2\). At \(k=0\), under the stated conventions, the unique zero-chromatic base is empty, and the outer palette quantifier is empty. Thus \(\tau=0\) and the numerical identity is \(h_1=1\). The disconnected endpoint at zero gives no extension of the range through \(k=1\).

For any extremal \(H\) as above, a vertex of degree less than \(k\) can be restored to a \(k\)-coloring of \(H-x\) using a color absent from its neighbors. Hence \(\delta(H)\ge k\). Since \(|H-N_H[x]|\ge h_k\), every vertex satisfies

\[
k\ \le\ d_H(x)\ \le\ h_{k+1}-h_k-1.
\]

In particular \(h_{k+1}\ge h_k+k+1\) for \(k\ge2\). From \(h_2=2\), summation gives \(h_k\ge k(k+1)/2-1\) for \(k\ge2\). The full construction on a minimum base gives \(h_{k+1}\le2h_k+1\). These bounds control the possible size of an individual jump without giving a vanishing relative upper bound.

## The one-set case and the remaining ratio estimate

There is an exact simplification for \(k\ge2\):

\[
h_{k+1}=1+\min\{\,|F|:\chi(F)=k,\ F\text{ triangle-free},\ \tau(F,k)=1\,\}.
\]

With a singleton family \(\{I\}\), every optimal coloring sees every color on \(I\). Indeed, for any color \(b\), take an apex color \(a\ne b\) in the cover condition. Append just one vertex adjacent to \(I\). The resulting graph is triangle-free, cannot be \(k\)-colored, and admits a \((k+1)\)-coloring. Conversely, for extremal \(H\), put \(F'=H-x\). Its chromatic number is exactly \(k\): deletion yields a \(k\)-coloring, while a \((k-1)\)-coloring would extend by a fresh color for \(x\). Every \(k\)-coloring of \(F'\) sees every color on \(N_H(x)\), or else the coloring would extend across \(x\). This neighborhood is independent, giving \(\tau(F',k)=1\) and \(|F'|=h_{k+1}-1\). The least order of an extension retaining both its unique clone and its apex is therefore \(h_{k+1}+1\), exactly one above the unrestricted minimum. This complements the equality \(\tau(H-N_H[x],k)=d_H(x)\), which concerns another induced graph.

Writing \(D_k=h_{k+1}-h_k\), the recurrence reads

\[
D_k=1+\min_F\bigl[(|F|-h_k)+\tau(F,k)\bigr].
\]

Both summands inside the minimum are nonnegative. Since \(h_k\ge k\to\infty\), the adjacent ratio tends to one exactly when there exists a choice of bases for every sufficiently large \(k\) with both summands \(o(h_k)\). Necessity follows by choosing a cost-minimizing base at each \(k\), and sufficiency by substitution. Equivalently one may require \(\tau=1\) on the chosen bases and \(|F|-h_k=o(h_k)\), by the one-set identity. The extremal deletion construction gives \(\tau=1\) with excess precisely \(D_k-1\), which is the size estimate still required. A density-one assertion permits infinitely many exceptional indices and does not imply the eventual bound.

The smallest nontrivial examples distinguish the two minimizations. For \(K_2\) the two singleton sets cover and both are necessary, giving \(\tau(K_2,2)=2\) and a five-vertex extension. For the path \(P_4\), its independent endpoints always get opposite colors under a proper two-coloring. They form one covering set, giving a six-vertex extension. Removing the apex leaves a five-cycle.

For \(C_5\), label the cyclic vertices \(0,1,2,3,4\). Its independent sets have size at most two. Under the proper coloring \((0,2,1,0,1)\), the only independent set meeting both colors 0 and 1 is \(\{0,2\}\). Taking apex color 2 forces that exact pair into every cover. Rotating this argument forces all five independent pairs. Conversely, these five pairs are exactly the full neighborhoods, which form a cover by the cloning argument. Thus \(\tau(C_5,3)=5\). The exact enumeration in the accompanying script checks these same example values independently.

## Lean correspondence and verification status

- The pinned upstream file `FormalConjectures/ErdosProblems/1013.lean`, blob `a188dab74530bf34b74e25702e5f78ca3772cf73` at revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, defines `_root_.Erdos1013.h3` at lines 44–45 as the natural infimum over exact chromatic equality for triangle-free graphs on `Fin n`. Its `_root_.Erdos1013.h3_le` at lines 49–51 accepts precisely an explicit witness. The ratio conjecture is `_root_.Erdos1013.erdos_1013.parts.ii` at lines 81–83. [Pinned upstream declaration](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/1013.lean#L39-L51)
- In pinned Mathlib `Coloring/Vertex.lean`, blob `8116036b084a495c605567b6888bbf1adfc8bee1`, `_root_.SimpleGraph.chromaticNumber_le_iff_colorable` derives `G.Colorable k` from an exact finite chromatic equality. `_root_.SimpleGraph.chromaticNumber_eq_iff_forall_surjective` takes this colorability hypothesis and quantifies over every coloring of `Fin k`. The recoloring argument above supplies a nonsurjective coloring under the contradictory assumption. [Pinned colorability API](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean#L445-L447)
- The existing guarded helper `_root_.MathFleetColorCover.base_chromaticNumber_eq_of_literal_minimum` uses the root projection `_root_.InfSet.sInf`. To extract chromatic number \(k\) under the review's indices substitute \(r=k-1\) for the helper's positive parameter, so its base palette is \(r+1=k\) and the higher palette is \(r+2=k+1\). The literal minimum matches the upstream definition after natural-to-extended-natural cast normalization. The hosted record gives exit 0 for the helper and its independently stated guard at run `46364122039`; its fields for a compiled catalog import, catalog acceptance, and recurrence formalization are false. [Exact guard and evidence record](https://github.com/tharunekam/open-math-agents/blob/719c3fae0a23c0bd40618690a619f258349210d5/research/math-fleet/workers/w02/runs/20261130T051825Z/EXACT_MINIMUM_VERIFICATION.json)
- In the inspected reduction source, blob `e7be8de4faaf2eb62839ea36be8fc5ea1207e753`, `_root_.OMA.R_Erdos1013_erdos_1013_parts_ii_R2.H2` requires for every integer \(m\ge1\) a cutoff \(K\) with \(m h_{k+1}\le(m+1)h_k\) for every \(k\ge K\). Equivalently it requires \(mD_k\le h_k\) eventually for each \(m\). None of the finite bounds above furnishes that upper estimate for arbitrary \(m\). [Inspected reduction declaration](https://github.com/tharunekam/open-math-agents/blob/8f25765fb90e6a449159638d3082a1cd62b03583/reductions/Erdos1013.erdos_1013.parts.ii.R2.lean#L33-L39)
