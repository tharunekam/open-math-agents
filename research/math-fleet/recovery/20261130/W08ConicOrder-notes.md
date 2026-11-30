# Exact normalized-conic order identities

## Status and scope

`W08ConicOrder.lean` is a **Mathlib-only algebra module kernel checked in actual hosted pass 18, with all twelve required reports accepted**: eight mathematical declarations and four independently expanded guards. Source inspection, symbolic arithmetic, and independent mathematical review are separate from the actual kernel evidence recorded below.

The module proves identities and inequalities for the explicit real-valued expression

\[
\Phi(U,V,W)=UVW+\frac1{UVW}+U+\frac1U+V+\frac1V+W+\frac1W.
\]

It does not assert a geometric realization of this expression, normalize an arbitrary conic, translate index orders into coordinate orders, replay the seven-point case certificate, derive a rainbow set, or close a catalogue obligation. Those are separate statements with additional geometric and finite hypotheses.

Repaired source: **10,785 bytes**, SHA256

`8781d90ca653bfd80fba90da1b4a099ce4309f6feb56a36ba7a49aee78bec6a3`.

## Exact source and dependency provenance

This formalization follows the same-repository mathematical argument in sections 1, 2, 6, and 8 of:

`research/erdos827-continuation/round3/geometry/SEVEN_ON_A_HYPERBOLA.md`

at project commit `4a70269a65ca7e854b93d099f917d0bc956a30c7`, Git blob `cb0f83081cbb4777e828a545c96b1a740669f117`. The full pinned document was read. [Exact mathematical source](https://github.com/tharunekam/open-math-agents/blob/4a70269a65ca7e854b93d099f917d0bc956a30c7/research/erdos827-continuation/round3/geometry/SEVEN_ON_A_HYPERBOLA.md).

Credit for the difference and virtual-parameter arguments belongs to that research source. The Lean statement boundaries, proof terms, explicit hypotheses, and guards are new recovery work. The source document's broader geometric bounds and finite certificate are not imported or asserted by this module.

The only Lean import is `Mathlib`, at the recovery environment's pin `0df444a360eaa60ab8c11dca51a86af692955474`, with Lean 4.33.1 source commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. No local W08 helper or original catalogue target is imported.

## 1. Exact variable difference and monotonicity

For nonzero `U,V,x,y`, the first theorem proves

\[
\Phi(U,V,y)-\Phi(U,V,x)
=(UV+1)(y-x)\left(1-\frac1{UVxy}\right).
\tag{1}
\]

This identity does not require positivity. The subsequent inequality theorems explicitly add

\[
U,V,x,y>0,\qquad UVxy>1.
\]

Under these premises the first and third factors on the right of (1) are positive. Thus `x < y` gives strict increase and `x ≤ y` gives nonstrict increase. The equality case in the latter statement is handled directly.

The proof of positivity of the third factor uses the exact algebra

\[
1-\frac1D=\frac{D-1}{D},\qquad D>1.
\]

No logarithm, differentiability theorem, convexity assumption, or implicit domain restriction is used.

## 2. The virtual endpoint

Assume `A,i,j,k > 0`, `i < j < k`, and

\[
Aijk>1.
\]

Put `L0 = jk/i`. The theorem `virtual_comparison` supplies all four of the following conclusions:

\[
L_0>0,
\]

\[
\Phi(A,i,L_0)-\Phi(A,j,k)
=\left(1+\frac1{jk}\right)\frac{(j-i)(k-i)}i,
\tag{2}
\]

\[
\Phi(A,j,k)<\Phi(A,i,L_0),
\]

\[
AiL_0^2>1.
\tag{3}
\]

The exact difference (2) follows because `i*L0 = j*k`, so the triple-product and reciprocal-product terms cancel. Every factor on its displayed right-hand side is positive.

For (3), `i*L0 = j*k` and the strict ordering give `j < L0` and `k < L0`. Hence `jk < L0²`. Multiplying by the positive number `Ai` and applying the explicit premise `Aijk > 1` proves the needed threshold.

The virtual endpoint is a real number, not an additional point of a finite configuration. It need not be distinct from every existing coordinate, including the apex. The statements are rational algebra and do not silently require that distinctness.

## 3. A large outer-pair product precludes equality

Now assume positive `A,i,j,k,l`, strict order `i < j < k < l`, and the same threshold `Aijk > 1`. If

\[
il\ge jk,
\]

then `L0 ≤ l`. The preceding threshold and positivity imply

\[
AiL_0l\ge AiL_0^2>1.
\]

The nonstrict version of (1), with fixed variables `A,i`, therefore gives

\[
\Phi(A,i,L_0)\le\Phi(A,i,l).
\]

Combining this with the strict virtual gap proves

\[
\Phi(A,j,k)<\Phi(A,i,l).
\tag{4}
\]

This is `product_ge_forces_strict`. Its immediate contrapositive, `equality_forces_product_lt`, retains all the same hypotheses and gives

\[
\Phi(A,i,l)=\Phi(A,j,k)\quad\Longrightarrow\quad il<jk.
\tag{5}
\]

The threshold involving `A,i,j,k` is an explicit premise in both theorems. The proof does not infer it merely from positivity or ordering.

## 4. Strict change of sign at another positive apex

Write `P = il`, `Q = jk`, and

\[
\Delta(Z)=\Phi(Z,i,l)-\Phi(Z,j,k).
\]

For nonzero `A,B,i,j,k,l`, `apex_difference` proves the exact identity

\[
\Delta(B)-\Delta(A)
=(P-Q)(B-A)\left(1+\frac1{ABPQ}\right).
\tag{6}
\]

The scalar crossing theorem then assumes the full positive ordered setting from section 3, a positive `B`, and a selected equality at `A`. Equation (5) makes `P-Q` negative, while the final factor in (6) is positive. Since `Δ(A) = 0`, the sign of `Δ(B)` follows directly:

\[
B<A\quad\Longrightarrow\quad\Phi(B,j,k)<\Phi(B,i,l),
\]

\[
A<B\quad\Longrightarrow\quad\Phi(B,i,l)<\Phi(B,j,k).
\]

The theorem also returns `il < jk`. It quantifies over every positive `B`. When `B = A`, neither strict-order premise applies; it makes no incorrect strict claim at the equality point. It likewise makes no claim about signs at other apexes before an equality has been selected.

## Public interface and verification boundary

| Declaration | Purpose |
| --- | --- |
| `variable_difference` | Exact change of the third parameter, with nonzero premises. |
| `variable_strict_mono` | Strict increase when the changing parameter increases and `UVxy > 1`. |
| `variable_mono` | Nonstrict counterpart, including equal endpoints. |
| `virtual_comparison` | Positive virtual endpoint, exact positive gap, and `AiL0² > 1`. |
| `product_ge_forces_strict` | The outer-pair product comparison forces a strict expression comparison. |
| `equality_forces_product_lt` | Selected outer/inner equality forces `il < jk`. |
| `apex_difference` | Exact change of the outer-minus-inner difference as the apex changes. |
| `single_crossing` | Both strict crossing directions, with the selected equality and full hypotheses. |

The four guards independently expand the complete rational expression in the variable difference, virtual comparison, outer-product comparison, and crossing statements. They use root-qualified candidate declarations and retain every nonzero, positivity, ordering, threshold, and selected-equality premise. No guard substitutes a target definition that encodes the desired conclusion.

Independent symbolic arithmetic reduced the differences in (1), (2), and (6) exactly to zero. A separate reviewer checked the virtual threshold, monotonicity application, product direction, crossing signs, and guards, finding no concrete blocker. The source gate reports one `Mathlib` import, twelve root-qualified report commands, and no prohibited proof token or declaration.

The actual hosted retry accepted these repaired bytes and all twelve expected dependency reports. That acceptance certifies the displayed algebraic statements. Connecting them to actual circumradii and the broader geometric argument remains separate work; the finite scalar composition is checked independently in W08ConicSeven.

## Actual pass 16 diagnostics and exact repair

[Run 46373611706](https://github.com/tharunekam/open-math-agents/actions/runs/46373611706),
project commit `7547086510234841446f69ef8f507206fd49a025`, checked the original
10,666-byte source at SHA256
`a7c4709331fdda0ed7c518003f63cf12e2751ed1e437f8dd0db5983037edf9f0`.
The full log has SHA256
`b70cc8ba7c1369d5b3bfdb9d56cebf1ead617b27732c8c4e0b281be2a86f2dfb`.
The submitted source, full compiler log, and failure record were inspected
before repair. The compiler exited with code 1 after 6.685 seconds, without
a timeout. The module was not accepted; failed proof sites contaminated
their dependent reports with an unapproved elaboration-recovery dependency.

There were four failed proof sites:

1. At original line 60, `linarith` did not use `x ≠ y` to derive strict
   inequality from `x ≤ y`. The repaired proof derives `x < y` explicitly:
   otherwise `y ≤ x`, antisymmetry gives `x = y`, contradicting the existing
   disequality. It then invokes the same strict monotonicity theorem.
2. At original lines 82 and 87, `mul_lt_mul_left` requested unconditional
   strict multiplication monotonicity on the reals. The intended multiplier
   `i` is explicitly positive, so both calls now use
   `mul_lt_mul_iff_of_pos_left hi`.
3. At original line 124, `mul_le_mul_left hi` had the wrong function type
   for an equivalence and did not admit `.mp`. The repaired call is
   `mul_le_mul_iff_of_pos_left hi`, again using the existing positive premise.

The exact pinned primary API was read in
[Mathlib/Algebra/Order/GroupWithZero/Defs.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Order/GroupWithZero/Defs.lean),
Git blob `40e8ee9d4c90cd7de002282692c26aff90da3ac2`. Its aliases have the
required orientation: for `0 < a`, `a*b < a*c ↔ b<c` and
`a*b ≤ a*c ↔ b≤c`. The multiplier is the left-hand factor in both uses.

Reversing these four proof-site edits reproduces the actual pass 16 source
exactly. Every mathematical statement, Phi definition, expanded guard,
report command, and other proof fragment is unchanged. No positivity or
ordering hypothesis was added, no conclusion was weakened, and no compiler
limit or verifier rule was changed. The subsequent fresh pass 18 accepted
all twelve actual reports for this repaired candidate.

## Actual pass 18 acceptance

[Run 46376497634](https://github.com/tharunekam/open-math-agents/actions/runs/46376497634)
checked project commit `8e69424b810b2ce7356790912765a642ab670932`.
Artifact `15357360128` is 724,190 bytes with verified ZIP SHA256
`1268ef2a3cf3ff069d85f1936f3b9bb979ad7fcb27e13ed60b42beb12ee4ccda`.
The exact source, full compiler log, compiled output, and all twelve recorded
dependency maps were read and independently hashed before this update.

| Evidence | Recorded value |
| --- | --- |
| Source SHA256 | `8781d90ca653bfd80fba90da1b4a099ce4309f6feb56a36ba7a49aee78bec6a3` |
| Source size | 10,785 bytes |
| Status | `kernel_checked`, foundation stage |
| Compiler exit and elapsed time | `0`, no timeout, 5.782 seconds |
| Required and accepted reports | 12 |
| Produced `.olean` SHA256 | `c0a3020dd1ba1f776e391cd630e9710f4da35c1e68bb20e29c1a8e8ed6268b2b` |
| Full log SHA256 | `093f74158a0a93f80cac12f2481c004789ea0563118c57b60480c29752d1d07d` |
| Prepared manifest SHA256 | `abffc6aba0b2b8121b2c155cb978209503fcaf04ba81ff3ff388c9185ff58133` |
| Runtime environment SHA256 | `5f64a87bd5bd0fe951179670bcb4745957279c9f1a2edfc76340a4193f78695f` |

Every mathematical and expanded-guard report lists exactly `propext`,
`Classical.choice`, and `Quot.sound`. Source bytes remained unchanged.
The log contains only style, unused-variable, or unreachable-tactic warnings;
the earlier proof errors and unapproved recovery dependencies are absent.

The same run accepted the unchanged SevenOrder certificate and the new
ConicSeven composition, for twenty-six module reports in total. This notes
update changes no successful Lean source. Artifact reconciliation is not a
separate kernel invocation or a catalogue submission.
