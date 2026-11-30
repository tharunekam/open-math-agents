# W08 conic row sums: a quartic obstruction

Date: 2026-11-30 UTC. Status: **kernel checked in actual hosted pass 13, with all ten required reports accepted**. The source is a standalone, Mathlib-only algebraic module for the final row-sum step of [W08ConicBranch-notes.md](W08ConicBranch-notes.md). It contains no geometry import, new axiom, catalogue declaration, or proof of the premise that a geometric coloring has uniform rows.

The result is stronger than the eighteen-parameter specialization needed in that discussion:

> If `A` and `K` are nonzero real numbers, `U` is a finite set of nonzero real numbers, and all rows of the displayed rational expression have one common sum, then `U.card ≤ 4`.

Members of a finite set are distinct. Positivity, a squared-parameter representation, and exclusion of `A` from `U` are unnecessary for this algebraic implication. The actual geometric interpretation needs its own hypotheses and proofs, listed below.

## 1. Exact expression and hypotheses

The source defines

\[
F_{A,K}(u,v)=
\frac{(Au+K)(Av+K)(uv+K)}{4KAuv}.
\]

`W08ConicRows.RadiusSquare` is exactly this expression. Its name records the intended application; the definition alone does not establish that it is a circumradius.

The uniform-row hypothesis is

\[
\exists C\in\mathbb R,\quad
\forall u\in U,\quad
\sum_{v\in U\setminus\{u\}}F_{A,K}(u,v)=C.
\]

The theorem explicitly assumes `A ≠ 0`, `K ≠ 0`, and `∀ v ∈ U, v ≠ 0`. The denominator is therefore nonzero for every summand in a row. These conditions cannot simply be dropped: Lean's totalized division makes the displayed expression zero when `A = 0` or `K = 0`, in which case arbitrarily large sets have constant zero rows.

The common value `C` is an arbitrary real number. No sign or size assumption on it is required. The cardinality bound also covers empty and small sets, for which a row condition can be vacuous or easy to satisfy. The module does not claim that four is the best possible bound under additional positivity assumptions.

## 2. Finite-sum calculation

Let

\[
n=|U|,\qquad S=\sum_{v\in U}v,\qquad
T=\sum_{v\in U}\frac1v.
\]

Clearing only nonzero denominators gives the pointwise identity

\[
4K F_{A,K}(u,v)=
(Au+K)v+
\left(K^2+\frac{K^3}{Au}\right)\frac1v+
K(A+u)+K^2\left(\frac1A+\frac1u\right).
\]

The proof first establishes this identity with `field_simp` and `ring`. It then sums over `U.erase u` and uses three finite-set identities:

\[
\sum_{v\in U\setminus\{u\}}v=S-u,
\qquad
\sum_{v\in U\setminus\{u\}}\frac1v=T-\frac1u,
\qquad
|U\setminus\{u\}|=n-1.
\]

The last equality is first proved for natural cardinalities, cast to the reals, and then rearranged. Every subtraction involving `n` in the displayed coefficients is **real subtraction**. There is no use of truncated natural subtraction in the row formula.

The exact resulting formula is

\[
\begin{aligned}
4K\sum_{v\in U\setminus\{u\}}F_{A,K}(u,v)
={}&-Au^2+(AS+(n-2)K)u\\
&+K((n-1)A+S)+\frac{(n-1)K^2}{A}+K^2T\\
&+\frac{(n-2)K^2+K^3T/A}{u}
-\frac{K^3}{Au^2}.
\end{aligned}
\]

For `n = 18`, the two cardinality coefficients become exactly `17` and `16` in the branch discussion. This module proves the general formula rather than requiring an eighteen-element hypothesis for each algebraic step.

## 3. The quartic and the root contradiction

For a proposed common row value `C`, define

\[
\begin{aligned}
P(Z)={}&-AZ^4+(AS+(n-2)K)Z^3\\
&+\left(K((n-1)A+S)+\frac{(n-1)K^2}{A}+K^2T-4KC\right)Z^2\\
&+\left((n-2)K^2+\frac{K^3T}{A}\right)Z
-\frac{K^3}{A}.
\end{aligned}
\]

`W08ConicRows.RowPolynomial` is the literal sum of these five polynomial monomials. Two private lemmas prove that its natural degree is at most four and that its coefficient of degree four is exactly `-A`. They do not assume that the polynomial is zero or that its rows are constant.

The public evaluation identity is

\[
P(u)=u^2\left(
4K\sum_{v\in U\setminus\{u\}}F_{A,K}(u,v)-4KC
\right),\qquad u\in U.
\]

Constant rows make every `u ∈ U` a root. If `|U| > 4`, the pinned Mathlib theorem

```lean
Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero'
```

forces `P = 0`. Taking the coefficient of degree four then gives `-A = 0`, contradicting the explicit hypothesis `A ≠ 0`. This proves `U.card ≤ 4`, and hence rules out uniform rows for a set of eighteen distinct nonzero values.

The proof does not assume that each element of `U` is an indexed root with an independent distinctness premise. `U` is itself a finite set, and the finite-set form of the library root theorem counts its distinct elements directly.

## 4. Public declarations and independent guards

| Mathematical declaration | Exact purpose |
|---|---|
| `scaled_row_formula` | Sum the full rational expression and obtain the general finite-row formula. |
| `row_polynomial_eval` | Identify the quartic evaluation with the cleared difference from a common row value. |
| `uniform_rows_card_le_four` | Deduce `U.card ≤ 4` from nonzero parameters and uniform rows. |
| `no_uniform_rows_eighteen` | Exclude a common row value when `U.card = 18`. |
| `positive_no_uniform_rows_eighteen` | Supply the nonzero premises from positive `A`, `K`, and elements of `U`. |

Five guards independently display the intended specifications:

- `W08ConicRowsGuards.scaled_row_explicit` expands the full rational summand and the row formula.
- `W08ConicRowsGuards.cleared_row_explicit` expands both the quartic evaluation and the full rational row.
- `W08ConicRowsGuards.card_bound_explicit` states the cardinality implication with the rational row written out.
- `W08ConicRowsGuards.eighteen_explicit` gives the eighteen-element nonzero case without using the candidate radius definition in its statement.
- `W08ConicRowsGuards.positive_eighteen_explicit` gives the positive eighteen-element case with the same expanded expression.

The source ends with **ten root-qualified axiom-print commands**, one for each of these five mathematical declarations and five guards. Actual hosted pass 13 accepted all ten names, successful compiler exit, unchanged source bytes, and only the permitted axioms. Merely parsing the source or checking its arithmetic with another system does not satisfy that gate.

## 5. Exact dependency inspection

The only import is `Mathlib`. The intended environment is the existing recovery toolchain: Lean `4.33.1`, Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. No fork proof module or formal-conjectures target is imported by this file.

The following exact pinned source APIs were read before writing the proof:

| Pinned Mathlib source | Git blob | API used |
|---|---|---|
| [Algebra/Polynomial/Roots.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Polynomial/Roots.lean) | `d1eebd0d5f407427175cc06bb87e7cc1eb73861e` | Finite-set root theorem with arguments polynomial, root set, evaluations, strict degree bound. |
| [Algebra/Polynomial/Degree/Lemmas.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Polynomial/Degree/Lemmas.lean) | `5752203baf7fbae78399d6e784cb2505f693bef2` | `natDegree_le_iff_coeff_eq_zero`. |
| [Algebra/Polynomial/Coeff.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Polynomial/Coeff.lean) | `084d9feb1abc0a552d6e04240c47d50ea78dd9c3` | `coeff_C_mul_X_pow` and polynomial coefficient simplification. |
| [Algebra/Polynomial/Eval/Defs.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Polynomial/Eval/Defs.lean) | `c42ff574f952192ec1f14d4e4c4091432ab0aec7` | Evaluation of sums, products, constants, powers, and `X`. |
| [Algebra/BigOperators/Group/Finset/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean) | `b7faa997208659115d93cbefa5faca923d861a09` | `sum_erase_add`, generated by the inspected `to_additive` theorem `prod_erase_mul`. |
| [Data/Finset/Card.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Finset/Card.lean) | `4e5dc19df677dc5a9aa4a46067990ce08624547d` | `card_erase_add_one`. |

The root theorem's exact inspected signature is

```lean
lemma eq_zero_of_natDegree_lt_card_of_eval_eq_zero' {R}
    [CommRing R] [IsDomain R]
    (p : R[X]) (s : Finset R)
    (heval : ∀ i ∈ s, p.eval i = 0)
    (hcard : natDegree p < s.card) : p = 0
```

## 6. What is still needed for the geometric application

For the proposed rectangular-hyperbola branch argument, the substitutions are

\[
A=a^2,\qquad K=\kappa^2,\qquad
U=\{b^2:b\text{ is one of the other eighteen parameters}\}.
\]

To apply the positive eighteen-element theorem, a separate development must supply all of the following:

1. An isometric normalization to a nondegenerate rectangular hyperbola and nonzero parameters. An arbitrary affine normalization would not justify the radius expression.
2. The exact identification of `F_{A,K}(b²,c²)` with the squared circumradius of the original triangle, using the original geometric predicate.
3. Injectivity of squaring on the selected same-sign branch, giving a finite set of eighteen distinct positive squared parameters.
4. A finite matching/counting argument forcing a common radius palette at one apex.
5. A justified reindexing of that palette equality as the uniform row sum appearing in the theorem.

These are not assumptions silently generated by the module, and none is claimed to follow from a scalar budget alone. The module's role is precisely the algebraic contradiction once those facts have been proved. The broader common-conic reduction and a catalogue solution remain outside its conclusion.

## 7. Validation and frozen bytes

Independent symbolic arithmetic checked the pointwise scaled identity, the finite-row formula after substituting the three erase identities, and the quartic evaluation identity. Each difference simplified exactly to zero; the constructed polynomial has degree four and coefficient `-A` in the symbolic calculation. These checks catch transcription errors, but do not establish Lean elaboration or axiom acceptance.

Current checked source: `W08ConicRows.lean`, **10,916 bytes**, SHA256 `14988aad2d617bfa0508d8f295f55045f3335a6aa6e39dcb1a20cb58a523046a`. The original source at `7d48a51de5f9f403af39803ae4b9bcc6b02e550c65bedb857c7d14536ac1a2ac` was actually compiled in hosted pass 11 and rejected at the three proof sites detailed below. The repaired source passed its actual retry in hosted pass 13, with the exact records in section 9. No local Lean runtime was used, and this module does not inherit successful evidence from earlier helpers. The successful Lean source bytes remain unchanged.

Only the new `W08ConicRows.lean` and this notes file are owned by this task. Existing helper files, worker branches, leases, CONTROL records, and catalogue entries are unchanged by this work.

## 8. Actual pass 11 diagnostics and bounded repair

The source at SHA256 `7d48a51de5f9f403af39803ae4b9bcc6b02e550c65bedb857c7d14536ac1a2ac`
was checked in [run 46368537829](https://github.com/tharunekam/open-math-agents/actions/runs/46368537829),
project commit `21dfaea118ed29d960890370fcafc844e597f962`.
The artifact archive has SHA256
`f732e358f56e0c788edb85c1277c1628bd71c9f6a86aae8377c7352104f66d95`.
The full compiler log and exact submitted source were read before making
changes. There were three unsolved goals, at original source positions
84:76, 91:45, and 102:44. The dependent requested reports therefore contained
an unapproved recovery dependency, and the module was not accepted.

The first goal was a finite-sum normalization failure. Recursive simplification
had distributed the constant summand's internal additions, but left the first
linear sum uncollected. The repair uses a fixed sequential rewrite list:
split the outer sum twice, collect its two nonconstant scalar multiples, and
then evaluate the remaining constant sum. This preserves the exact finite
carrier and the whole constant expression. No row formula or hypothesis changed.

The two polynomial goals had one common cause: broad simplification expanded
`Polynomial.C` over sums and products inside the monomial coefficients before
`coeff_C_mul_X_pow` could match. The repair first uses only `RowPolynomial`,
`coeff_add`, and `coeff_C_mul_X_pow`. At degrees greater than four, the five
explicit `n ≠ 0,1,2,3,4` facts close those five coefficient cases. At degree
four, numerical simplification runs only after those coefficients have been
eliminated. The exact pinned coefficient theorem was read again and has the
orientation `if n = k then x else 0`.

Only those three diagnosed proof fragments changed. The definitions, every
theorem statement, the entire guard namespace, and all ten report commands
were compared against the actual pass 11 artifact and retained unchanged.
No extra assumption, numerical limit increase, replacement target, or
stronger automation was introduced. The subsequent pass 13 supplied successful
compilation and all ten approved actual reports for these repaired bytes.

## 9. Actual pass 13 acceptance

[Run 46370507797](https://github.com/tharunekam/open-math-agents/actions/runs/46370507797)
checked project commit `a1a94fb238894fbb76ead73fcea8703bec8f8f09`.
The artifact archive has verified SHA256
`bea335b4a056c4ce94b5eee9d0cb74d916642675857f2fc1fdd846a7fe6c64ec`.
The exact submitted source, compiler log, produced object, and check record
were read and independently hashed before updating this status.

| Evidence | Recorded value |
| --- | --- |
| Source SHA256 | `14988aad2d617bfa0508d8f295f55045f3335a6aa6e39dcb1a20cb58a523046a` |
| Source size | 10,916 bytes |
| Check status | `kernel_checked`, foundation stage |
| Compiler exit | `0`; no timeout |
| Elapsed compilation | 6.287 seconds |
| Required and accepted reports | 10 |
| Produced `.olean` SHA256 | `3f67914695549dd4b63e28ffa6ed12a8f6b5595e903cb5ffac1a75c59dfa9983` |
| Compiler log SHA256 | `9054584842f4f2078cf0050426034a4172938d1f2d34278a33604ada23e85aa8` |
| Prepared manifest SHA256 | `3efdabd37bc90a5bc9fc9bb82844689785648bed45d061398c6de65d855cf075` |
| Runtime environment SHA256 | `cef75d6d80eec16bb2214f82a404c2c61ac7cc0a47366be524e50ca02adfb4d7` |

Every one of the five mathematical declarations and five expanded guards
reported exactly `propext`, `Classical.choice`, and `Quot.sound`. The verifier
record confirms unchanged source bytes and accepted all requested declarations.
The log contains only three style warnings about unnecessary sequential tactic
focus; none changes the statements or dependency reports.

The same run accepted the two later modules in the requested three-module
algebra batch. This note records only this module's own evidence. Its theorem
remains the explicit rational uniform-row obstruction described above; the
geometric realization, conic normalization, and catalogue target are not
conclusions of this module or its successful compilation.
