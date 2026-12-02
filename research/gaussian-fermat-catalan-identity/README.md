# An additional primitive Gaussian Fermat–Catalan identity

The exact identity is

\[
(26823i)^7+\bigl(1451071247740792(1-i)\bigr)^2
=(24216156455i)^3.
\]

The three bases are pairwise coprime Gaussian nonunits, and the reciprocal-exponent sum is \(41/42<1\). The identity is outside all twenty explicitly recorded prior classes in `excluded_classes.json`, even after reordering signed powered terms, applying a common Gaussian unit, simultaneously conjugating, or re-expressing an existing powered term with another base and exponent.

This answers the finite-exclusion construction question represented by that inventory. It does not prove the general Fermat–Catalan finiteness conjecture. Historical priority, repository acceptance and eligibility for the published prize are separate questions. The literature audit and external review remain in progress; no prize award is claimed.

## Direct proof

Set

\[
c=26823,\qquad m=1451071247740792,\qquad b=24216156455.
\]

Exact integer arithmetic gives

\[
\begin{aligned}
c^7&=9989677021949269243835780321847,\\
2m^2&=4211215532040037903928041574528,\\
b^3&=14200892553989307147763821896375.
\end{aligned}
\]

The first two integers add to the third. Since \(i^7=i^3=-i\) and \((1-i)^2=-2i\), multiplying the scalar equality by \(-i\) gives the displayed Gaussian identity.

Let \(X=ci\), \(Y=m(1-i)\), and \(Z=bi\). The following coefficients certify pairwise coprimality directly. Each row satisfies \(sA+tB=1\) in \(\mathbb Z[i]\).

| Pair \((A,B)\) | \(s\) | \(t\) |
| --- | --- | --- |
| \((X,Y)\) | \(-379227135169927i\) | \(-3505-3505i\) |
| \((X,Z)\) | \(3874873933i\) | \(-4292i\) |
| \((Y,Z)\) | \(7010633504+7010633504i\) | \(840176988863337i\) |

A common divisor of either pair would divide 1. Independently, their norms are

\[
N(X)=719473329,\quad
N(Y)=4211215532040037903928041574528,\quad
N(Z)=586422233453038167025,
\]

and every pair of these ordinary integers has gcd 1. All norms exceed 1, so no base is zero or a unit. Finally,

\[
\frac17+\frac12+\frac13=\frac{41}{42}<1.
\]

## Exclusion of the twenty recorded classes

A common Gaussian unit and complex conjugation preserve each powered-term norm; permutation only reorders the three norms. Every powered-term norm in the twenty old identities is at most

\[
814643906939963190206891401201 < 10^{40}.
\]

The candidate already has

\[
N(X^7)=99793647002861220745677793254810474512140524850028674905491409
>10^{40}.
\]

It therefore cannot belong to any of the twenty recorded classes. The comparison concerns powered terms, so merely changing a root or exponent in an old identity cannot evade it. This finite, fully specified exclusion is not a claim to have exhaustively searched all historical literature.

## Reproducible discovery

The search used the Klein-quartic model and covariants in Sections 7.1–7.3 of Poonen, Schaefer and Stoll, *Twists of X(7) and primitive solutions to x²+y³=z⁷*, [arXiv:math/0508174](https://arxiv.org/abs/math/0508174), published in Duke Mathematical Journal 137 (2007), 103–158.

Use their model (7.4) with \(A=-30\), \(B=272\), and point \((4:-20:1)\). The defining quartic vanishes at this point. Exact differentiation and determinant calculations give

\[
\Psi_6=-2^8 3^{11}c,\qquad
\Psi_{14}=2^{23}3^{30}b,\qquad
\Psi_{21}=2^{35}3^{45}m.
\]

Dividing \(\Psi_{14}^3\) and \(\Psi_{21}^2\) by their common integer gcd \(2^{69}3^{90}\) gives \(b^3\) and \(2m^2\). Their difference is exactly \(c^7\). The standalone script `reproduce_candidate.py` repeats these computations with exact SymPy polynomials. It requires no database or network access. The final proof above is independent of the search procedure.

```sh
python3 reproduce_candidate.py
```

## Formal verification

`GaussianFermatCatalan.lean` is a standalone Lean certificate using `import Init`. It represents Gaussian integers as pairs of integers with the usual explicit addition, multiplication, natural powers and norm. Coprimality is certified by the three displayed Bézout identities. The theorem `PeggCandidate.intrinsic_construction` proves the power identity, that every common divisor of each pair has a multiplicative inverse, the three norm bounds, the strict cross-multiplied reciprocal inequality, and exclusion of all twenty classes under the stated equivalence relation. That relation quantifies over every Gaussian integer with a multiplicative inverse, together with simultaneous conjugation and permutation. The certificate proves norm multiplicativity and that every such unit has norm 1. The exponents are the explicit constants 7, 2 and 3.

The original run and an independent replay both succeeded with Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The replay returned exit code 0. The reported axiom dependencies of `intrinsic_construction` are exactly Lean's standard `propext`, `Classical.choice` and `Quot.sound`. There are no `sorry` declarations, `native_decide` calls or added axioms. `lean-verification.json` records the exact source SHA-256, version, command, exit code and output; `lean-verification.log` contains the compiler output. `GaussianFermatCatalanMathlib.lean` separately proves `PeggCandidate.Standard.full_construction` using Mathlib's `GaussianInt`, `IsCoprime`, arbitrary units `GaussianIntˣ`, and the rational inequality `(1/7 + 1/2 + 1/3 : ℚ) < 1`. It also transports the twenty-class comparison to that standard ring. Both its original check and an independent replay returned exit code 0 with no warnings, and the same three standard axioms. `mathlib-verification.json` and `mathlib-verification.log` record the exact source and successful replay. Mathlib is pinned at `0df444a360eaa60ab8c11dca51a86af692955474` in formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. These are local kernel verification results; the repository's official `check-proof` workflow has not accepted this unregistered result.

This research contribution was developed with AI assistance for GitHub account `tharunekam`. Independent computational checks here mean separate arithmetic implementations and proof-checking runs within this project; they do not count as independent community approvals.

```sh
lean GaussianFermatCatalan.lean
```

For the standard Mathlib certificate, use a project with the pinned Lean and Mathlib versions and its compiled dependencies available:

```sh
lake env lean -j1 /absolute/path/to/GaussianFermatCatalanMathlib.lean
```

## Sources and review status

- Ed Pegg Jr.'s [Neglected Gaussians](https://mathpuzzle.com/Gaussians.html) states the construction challenge and a historical $10 offer per new example or class. Present payment availability is unconfirmed.
- Pegg's [Math Stack Exchange question](https://math.stackexchange.com/questions/69291/complex-solutions-for-fermat-catalan-conjecture) records further examples, including Oleg567's 2012 comments.
- The [2026 two-identity note](https://hexagonmath.org/pdf/2611.00682v1) verifies two identities already present in Oleg567's December 2012 comment; both are excluded here.
- `excluded_classes.json` records the eleven Gaussian and nine nonunit classical identities used for the precise comparison.
- `root-independent-audit.json` and `independent-arithmetic.json` record separate exact checks.

Status on 2 December 2026: exact identity and coprimality verified independently; finite exclusion formally certified; historical-priority assessment, repository review and sponsor adjudication pending.
