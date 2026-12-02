# MO 503885 and stability of probabilities under self-convolution

## Question and answer history

Ekene E. asks about all probability measures on finite groups, including nonabelian groups. The source and the registered Lean statement both use $\delta=\sum_g|(\mu*\mu)(g)-\mu(g)|$, the threshold $\delta\le1/10$, and distance $\sum_g|\mu(g)-u_H(g)|\le5\delta$. The convolution is the law of an ordered product of independent samples. The equivalent statistical-distance formulation has $\varepsilon=\delta/2\le0.05$ and $\operatorname{TV}(\mu,u_H)\le5\varepsilon$. The constant 5 is unchanged. [Original question](https://mathoverflow.net/questions/503885/classifying-the-nature-of-idempotents-on-finite-groups) · [Registered statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-503885.lean)

The Stack Exchange API returned one answer, by Freddie Manners, dated November 29, 2025, last edited December 2, 2025, and marked unaccepted. Its true answer ID is **504431**. The author proposes global localization followed by a local perturbative argument, explicitly leaves the group-uniform localization proof open, and sets aside the specific constants. His displayed separation of the two $\ell^1$ terms can be made by restricting $\mu_1*\mu_1$ to $H$ and its complement, since two elements outside a subgroup can have their product in either region. [Manners's answer](https://mathoverflow.net/a/504431) · [Direct API record](https://api.stackexchange.com/2.3/questions/503885/answers?site=mathoverflow&filter=withbody)

## The directly applicable prior theorem

Michael Ben-Or, Don Coppersmith, Mike Luby and Ronitt Rubinfeld studied this precise convolution metric on arbitrary finite groups. The June 2004 ECCC report gives, in Theorem 7, $\varepsilon\le0.0182\Rightarrow\inf_H\operatorname{TV}(\mu,u_H)\le5\varepsilon$. The revised December 2004 IBM report, Theorem 7, states the larger threshold **0.0273**, which corresponds to **0.0546** in the question's $\ell^1$ norm. Coauthor Rubinfeld gives the revised cutoff in her ICM article. The paper was subsequently published in *Random Structures & Algorithms* 32 (2008), 49–70. [June report, Theorems 6–7](https://eccc.weizmann.ac.il/report/2004/052/download/#page=17) · [Revised report, Theorem 7](https://dominoweb.draco.res.ibm.com/reports/rc23465.pdf#page=13) · [ICM article](https://people.csail.mit.edu/ronitt/papers/icm.pdf#page=9) · [Journal DOI](https://doi.org/10.1002/rsa.20182)

Theorem 6 in both reports gives a stronger local tool. If $\varepsilon\le0.06$ and one has any $H$ with $\operatorname{TV}(\mu,u_H)\le0.4$, the requested bound $5\varepsilon$ follows. Thus a sufficing new ingredient would show coarse $\operatorname{TV}$ localization at radius $0.4$ over the remaining interval $0.0273<\varepsilon\le0.05$. Their Example 3 is a distribution on a cyclic group of large prime order with defect around $0.15$ in statistical distance, outside this interval. [Theorems 6–7 and Example 3](https://dominoweb.draco.res.ibm.com/reports/rc23465.pdf#page=13)

### Independent check on two printed numerical steps

The short argument after Theorem 5 in the revised report needs care. Its written estimates give $21(0.0273)=0.5733$, while Theorem 6 needs a starting distance at most $0.4$. Also the proof's displayed conclusion $2t/(1-3t)<3t$ only holds at $t<1/9$, whereas the revised text uses $t<1/6$. The following replacements verify the gap at the printed cutoff.

In the notation of Theorem 2, the approximant $u_X$ has distance $\rho=\beta+\gamma+O(N^{-1})$ from the lifted measure $B$; here $\gamma$ denotes the report's tail mass called $\delta$. Put $s=2\beta+3\gamma$. The flattening inequality in Theorem 2 gives
$$
s\le \frac{12}{5}\left(1-\sqrt{1-\frac{25}{6}\varepsilon}\right)+O(N^{-1}).
$$
Couple two independent samples of $B$ to two independent uniform samples on $X$ using independent maximal couplings. The two ordered products disagree with probability at most $2\rho-\rho^2$. This replaces the $2\rho$ estimate for convolution in the report. The original one-sided correction in the last comparison with $u_X$ is $\gamma+O(N^{-1})$. In fact $(u_X*u_X)(x)\le1/|X|$ and, on $X$, transferring any excess above $1/|X|$ down to that threshold reduces the absolute error by exactly that excess. Thus
$$
t=\operatorname{TV}(u_X,u_X*u_X)
 \le \varepsilon+s-\rho^2+O(N^{-1})
 \le \varepsilon+s-s^2/9+O(N^{-1}).
$$
At $\varepsilon=0.0273$, the bound on $s$ is less than $0.140620$, and the upper bound for $t$ is less than $0.165724+O(N^{-1})<1/6$ for sufficiently large $N$. These bounds increase with $\varepsilon$ on the stated range. The strict margin allows all errors from their auxiliary $N$-fold lift.

Use Lemmas 10 and 11 of the revised report to get a subgroup $\widehat H$ of the lifted group. For $v_x=|X\cap xX|/|X|^2$, one has $|X|v_x>2/3$ on $\widehat H$ and $|X|v_x<1/3$ on its complement. The positive and negative discrepancies between $v$ and $u_X$ each have mass exactly $t$. Hence separately $|X\setminus\widehat H|\le(3/2)t|X|$ and $|\widehat H\setminus X|\le(3/2)t|X|$. For uniform measures the distance is one minus the intersection cardinality divided by the larger cardinality. It follows that $\operatorname{TV}(u_X,u_{\widehat H})\le(3/2)t$. Thus $\operatorname{TV}(B,u_{\widehat H})\le0.070310+(3/2)(0.165724)+O(N^{-1})<0.32$. Projecting the lifted group to $G$ maps subgroup Haar to subgroup Haar and contracts statistical distance. This puts the original measure in the starting range of Theorem 6. This check recovers the authors' stated **0.0273** bound. [Revised report, Section 3](https://dominoweb.draco.res.ibm.com/reports/rc23465.pdf#page=8)

## Other literature

Green, Manners and Tao, *Sumsets and entropy revisited*, Proposition 1.3, studies small **entropic Ruzsa distance** for variables on an abelian group. Small statistical distance between $\mu$ and $\mu^2$ does not give a group-size-independent bound on their entropy difference by entropy continuity alone. The hypotheses and conclusions therefore need a separate bridge. [Primary paper](https://arxiv.org/abs/2306.13403) · [Published article](https://doi.org/10.1002/rsa.21252)

Tom Sanders's *A quantitative version of the non-abelian idempotent theorem* studies decomposition of integer-valued functions with bounded Fourier algebra norm. It does not state an $\ell^1$ stability estimate for the self-convolution of nonnegative probability masses. The exact Kawada–Itô characterization addresses defect zero. [Sanders's theorem](https://doi.org/10.1007/s00039-010-0107-2)

A forward citation search for the 2008 article and targeted searches by the statistical-distance thresholds found no primary theorem extending arbitrary finite groups throughout the requested interval. This is a bounded literature search. The accompanying proof treats conjugation-invariant measures at the full requested cutoff, including all abelian groups. The search-phase question of whether the remaining interval admits a proof was superseded later on December 2, 2026 UTC. The subsequently completed full noncentral manuscript has SHA-256 `7bdaa117b71aa3c630f7d7be1516d743b74a0005a1453c6f6ade56aed1498ed7` and gives the factor $7/2$. The [independent full review](independent-full-review.md) checks all four sections. The [direct factor-five proof](short-route-review.md) retains the fractional scaling and obtains the factor $233/51$ from the first three sections. The historical sources above retain their stated cutoffs.
