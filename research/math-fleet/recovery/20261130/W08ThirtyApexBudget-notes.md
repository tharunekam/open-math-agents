# W08 conditional budgets for the proposed thirty-apex bound

Date: 2026-11-30 UTC. Status: **exact Mathlib-only source kernel checked in hosted run 46373611706, with all eight requested reports passing**. `W08ThirtyApexBudget.lean` proves conditional natural-number arithmetic. It does not prove that a geometric four-set has at most thirty fan apices, derive the incidence disjunction geometrically, or establish a catalogue target. The overall batch failed because the separate ConicOrder module failed; the successful arithmetic module retains its individual verified result.

With the complete earlier collision budget retained, the proposed incidence estimate yields

\[
\boxed{34578+19\delta+226q\le EX}.
\]

The additional explicit premise `EX ≤ 864 N` then gives

\[
\boxed{41\le N}.
\]

The refined collision premise is indispensable. The initially proposed list of primitive hypotheses omitted it and admitted the exact `EX=0` counterexample below. The new theorem includes the missing premise explicitly; it does not silently assume the desired lower bound.

## 1. Complete hypotheses

All variables are natural numbers. The raw arithmetic theorem assumes

\[
23310+21\delta+50t+238q\le EX,
\tag{B}
\]

\[
45288+19\delta+50t+226q\le EX+4I,
\tag{F}
\]

\[
P\le t,
\tag{S}
\]

and the complete disjunction

\[
I\le24P
\quad\text{or}\quad
I\le30\min(P,153)+12(P-153).
\tag{H}
\]

In (H), `P−153` is truncated **natural subtraction**. It is not replaced by an integer difference unless `153 ≤ P` has been established.

The primitive wrapper instead assumes

\[
389277\le E+25d,
\tag{P1}
\]

\[
2E+4A\le279720+EX+12q,
\tag{P2}
\]

\[
2E+6A\le303030+EX+24q+4I,
\tag{P3}
\]

\[
A=2d+2t+10q,\qquad A+\delta\le22644,
\tag{P4}
\]

together with (S) and (H). Its conclusion includes both derived raw budgets (B), (F), and the weighted lower bound. In particular, the refined coefficient-12 inequality (P2) is written out in the theorem and its independent guard.

The intended interpretations of the variables are the existing clean-five-set count `E`, bad-four-set count `d`, ordered adjacent collision count `A`, two-plus-two count `t`, all-equal count `q`, chord deficit `δ`, actual fan-incidence count `I`, and supported-four-set count `P`. The arithmetic source does not define those geometric counts or assert that an arbitrary numerical model realizes them.

## 2. Why the proposed incidence coefficients are 24 and 12

This paragraph describes the intended geometric input; it is not proved by this arithmetic module.

Assume a future geometric argument establishes that every supported four-set has at most thirty fan apices. If all supported four-sets have at most twenty-four apices, summing immediately gives the first branch `I ≤ 24P`.

Otherwise choose a reference four-set with at least twenty-five apices. The independently reviewed generalized overlap key requires the sum of two apex counts to be at least thirty-eight. A four-set with at least thirteen apices therefore has the same center as the reference, since `25+13=38`. Every supported four-set outside that center family has at most twelve apices. Combining a center-family size cap of 153 with the proposed thirty-apex cap yields the second branch of (H).

The geometric thirty-apex cap is the prospective consequence of [W08EighteenConic-notes.md](W08EighteenConic-notes.md), whose normalization, counting, and sextic steps are explicitly unformalized. This module takes (H) as a premise and therefore does not use that prospective result as if it were already proved.

## 3. Exact elimination of primitive counts

The raw budgets can be checked by explicit linear certificates. Write the following residuals over the integers to display the identities:

\[
s=E+25d-389277,\qquad
r=279720+EX+12q-2E-4A,
\]

\[
f=303030+EX+24q+4I-2E-6A,\qquad
c=22644-A-\delta.
\]

They are nonnegative under (P1)--(P4). Using `A=2d+2t+10q`,

\[
EX-23310-21\delta-50t-238q=2s+r+21c,
\]

\[
EX+4I-45288-19\delta-50t-226q=2s+f+19c.
\]

These are precisely (B) and (F). The Lean wrapper uses `omega` directly on the complete natural-number inequalities rather than introducing potentially truncated residual definitions.

The coefficients 21 and 19 come from eliminating `d` through the collision identity: `50d=25A−50t−250q`, followed by subtracting respectively `4A` or `6A`. The constants satisfy

\[
498834-21\cdot22644=23310,
\qquad
475524-19\cdot22644=45288.
\]

## 4. First incidence branch

If `I ≤ 24P`, (F) and `P ≤ t` give

\[
EX\ge45288-46t+19\delta+226q.
\]

The natural-number split at `t = 228/229` is exact:

- If `t ≤ 228`, the fan bound is at least `34800+19δ+226q`, because `45288−46·228=34800`.
- If `229 ≤ t`, (B) gives at least `34760+21δ+238q`, because `23310+50·229=34760`.

Thus this branch gives the stronger uniform lower bound

\[
EX\ge34760+19\delta+226q.
\]

At `δ=q=0`, the constant 34760 is attained in the first-branch scalar relaxation by

\[
(E,d,A,t,P,I,EX)
=(111952,11093,22644,229,229,5496,34760).
\]

The shadow, collision, cap, refined budget, and first incidence bound are equalities; the fan inequality has slack six. This model also happens to satisfy the second incidence branch, which is harmless: it still demonstrates sharpness within the first-branch subset.

## 5. Concentrated incidence branch and natural subtraction

Suppose the second branch of (H) holds.

### `P ≤ 153`

Here `min(P,153)=P` and natural `P−153=0`. Hence `I ≤ 30P`. Substituting in (F) and rearranging gives

\[
EX\ge34578+19\delta+226q
+50(t-P)+70(153-P).
\]

Both extra terms are nonnegative by the explicit order hypotheses. The constant is

\[
45288-70\cdot153=34578.
\]

### `153 ≤ P`

Here `min(P,153)=153`, and the exact natural-number identity

\[
(P-153)+153=P
\]

justifies cancellation. The incidence estimate becomes

\[
I\le2754+12P,
\]

because `30·153−12·153=2754`. The fan budget now gives

\[
EX\ge34578+19\delta+226q
+50(t-P)+2(P-153).
\]

Again both additional terms are nonnegative. The intermediate constant is `45288−4·2754=34272`, and `34272+2·153=34578`.

Both formulas agree at `P=153`. The Lean proof explicitly splits `P ≤ 153`; in the other branch it proves `153 ≤ P` and uses `Nat.sub_add_cancel`. It never rewrites truncated subtraction as an unrestricted integer difference.

Together with the first branch, this proves the stated weighted bound for all natural values satisfying the complete hypotheses.

## 6. Dense-pair integer threshold

Since the two weighted terms are nonnegative,

\[
34578\le EX\le864N.
\]

But

\[
864\cdot40=34560<34578,
\]

so `N ≥ 41`. The margin at forty is exactly eighteen. No decimal approximation or real-valued rounding is involved.

The geometric meaning of `N` and the bound `EX ≤ 864N` remain external inputs. The existing DensePairs interface is the intended source of that cap for the same coloring; this file does not choose a coloring or introduce a one-dense assumption.

## 7. Sharp scalar model and affine sharpness

The source and its independent witness guard contain the exact assignment

| Variable | Value |
|---|---:|
| `E` | 110052 |
| `d` | 11169 |
| `A` | 22644 |
| `t` | 153 |
| `q` | 0 |
| `EX` | 34578 |
| `δ` | 0 |
| `I` | 4590 |
| `P` | 153 |
| `N` | 41 |

The shadow, collision, cap, support bound, primitive fan inequality, concentrated incidence bound, raw fan inequality, and weighted bound are all equalities. The refined/base slack is 3618, and the dense-cap slack is `35424−34578=846`. The first incidence branch is false: `4590−24·153=918`.

Consequently the constant 34578 cannot be increased under the displayed scalar premises, and those premises with the dense cap cannot imply `N ≥ 42`.

There is also a direct family showing that the weighted affine bound is attained beyond the zero-deficit example. For even `δ ≥ 0` and natural `q` satisfying `δ+6q ≤ 1809`, set

\[
\begin{aligned}
A&=22644-\delta, &
d&=11169-\delta/2-5q,\\
E&=110052+25\delta/2+125q, &
EX&=34578+19\delta+226q,\\
t&=P=153, & I&=4590.
\end{aligned}
\]

All these values are nonnegative integers. The same equality constraints hold, and the refined/base slack is exactly `3618−2δ−12q`, which is nonnegative by the stated condition. In particular, `δ=2,q=0` and `δ=0,q=1` show that neither coefficient 19 nor coefficient 226 can individually be increased while keeping the other coefficients and constant fixed. This family is a mathematical certificate in these notes; the Lean witness declaration formalizes the single tabled instance.

This is affine sharpness, not a claim that the bound is the entire optimal integer envelope for every fixed `δ,q`. For example, the evenness of `A` can sharpen some odd-deficit cases, and the base budget becomes stronger when the weighted parameters are large.

Even the additional numerical dense-class decomposition does not invalidate the sharp tabled model. Take thirty-nine class sizes equal to 36, one equal to 33, and one equal to 21. All forty-one sizes lie between 13 and 36, and

\[
39\cdot36(36-12)+33(33-12)+21(21-12)
=33696+693+189
=34578.
\]

This is an exact numerical class-size certificate, not a geometric coloring or planar configuration. No assertion of geometric realizability is made for any scalar model here.

## 8. Counterexample when the refined premise is omitted

The original incomplete primitive list omitted (P2), and therefore did not supply (B). The following natural-number assignment satisfies every other listed primitive condition and the first incidence branch:

\[
(E,d,A,t,q,EX,\delta,I,P,N)
=(130852,10337,22644,985,0,0,0,23640,985,0).
\]

Indeed,

\[
A=2d+2t=22644,\qquad A+\delta=22644,
\]

\[
E+25d=389277,\qquad P=t,\qquad I=24P,
\]

and

\[
2E+6A=397568\le397590=303030+EX+24q+4I.
\]

It even satisfies `EX ≤ 864N` with both sides zero. Thus neither the positive lower bound nor `N ≥ 41` follows from that incomplete premise set.

The missing refined inequality fails by 72560:

\[
2E+4A=352280>279720=279720+EX+12q.
\]

Equivalently, the omitted base would demand `72560 ≤ EX=0`. This counterexample identifies the precise dependency repaired in the new source. It is not an error in the earlier checked coefficient-12 budget.

## 9. Source interface, guards, and validation status

The source imports only `Mathlib`, using the existing intended Lean `4.33.1` / Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` environment. It changes no earlier EnhancedBudget, DensePairs, or ConicRows source.

There are four public mathematical declarations:

1. `W08ThirtyApexBudget.weighted_excess` — complete raw hypotheses imply the weighted bound.
2. `W08ThirtyApexBudget.budgets_from_counts` — complete primitive hypotheses imply both raw budgets and the weighted bound.
3. `W08ThirtyApexBudget.dense_pair_count_ge_41` — the additional dense cap implies the integer threshold.
4. `W08ThirtyApexBudget.scalar_witness` — the exact tabled model satisfies every displayed primitive and derived constraint.

Four independent guards repeat the full natural-number specifications: `weighted_exact`, `counts_exact`, `dense_count_exact`, and `witness_exact`. No guard derives its target from the candidate theorem's type. All eight declarations have root-qualified axiom-print commands.

The proof scripts use `omega` and `norm_num` and contain no source holes. The integer witnesses, branch constants, residual certificates, and class-size identity were independently checked. A separate read-only reviewer found no mathematical, statement, natural-subtraction, or guard defect. These checks do not replace a Lean run.

Checked source: **7,325 bytes**, SHA256 `295b29b646f3c35133ed80c6166233936d8d1b8138a5df25eab37ad2a8a5d29c`. Actual passing reports: **8**. This source has its own successful compilation evidence, rather than inheriting the status of EnhancedBudget. Its geometric incidence disjunction remains an explicit conditional premise.

## 10. Actual hosted success: pass 16

The exact source passed in [run 46373611706](https://github.com/tharunekam/open-math-agents/actions/runs/46373611706), job `141700382925`, attempt 1, at review commit `7547086510234841446f69ef8f507206fd49a025`.

| Evidence | Recorded value |
|---|---|
| Lean exit code | 0 |
| Elapsed compilation time | 4.529 seconds |
| Actual requested reports | 8, all present |
| Source SHA256 | `295b29b646f3c35133ed80c6166233936d8d1b8138a5df25eab37ad2a8a5d29c` |
| Fresh `.olean` SHA256 | `d8b9ac785c2c668f98a0849d512216436d68f979dc28bc006ea781b4e00c88c5` |
| Actual log SHA256 | `8434e4abb8107e40ff0a7e58dedc2fea87b0e5183de58fca83ef39caa2eba8c3` |
| Artifact ID | `15355792473` |
| Artifact ZIP bytes | 379791 |
| Artifact ZIP SHA256 | `82e24e26ad1c74fab8eea3a9e2ed3ed12f7e027f58607050538d35db5dba7e09` |

The weighted, primitive-count, dense-count theorems and their corresponding guards report only `propext` and `Quot.sound`. The scalar witness and its guard additionally report `Classical.choice`. No other axiom appears in any of the eight actual reports.

The coordinator independently verified the artifact digest and exact source, log, output, run, request, environment, and stage bindings. The author then read the extracted `checks.json`, all eight actual report lines, and the local receipt, and independently recomputed the log digest. No local Lean rerun was performed.

The local receipt is `/workspace/scratch/3b90df537f4e/w08-hosted-evidence/run-46373611706/RECEIPT.json`; logs and frozen sources are in its sibling `extracted` directory. The overall receipt remains `failed_or_incomplete` because ConicOrder failed. The original source is unchanged, including its historical precompile comment; this section records the current verified status of those exact bytes. No catalogue obligation is asserted closed.
