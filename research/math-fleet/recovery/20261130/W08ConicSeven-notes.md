# Seven scalar parameters force five distinct triangle values

## Status and exact scope

`W08ConicSeven.lean` is **kernel checked in actual hosted pass 18, with all
eight required reports accepted**. It is a Mathlib foundation composition
of the separate `W08ConicOrder` rational inequalities and `W08SevenOrder`
finite certificate. The accepted reports cover five mathematical declarations
and three fully expanded guards. Source review and the finite audits below
are separate from the actual hosted Lean evidence recorded at the end.

The explicit hypotheses are a map `ρ : Fin 7 → ℝ` satisfying:

1. `0 < ρ a` for every label `a`;
2. strict increase: `a < b` implies `ρ a < ρ b`;
3. `ρ a * ρ b * ρ c * ρ d > 1` for every four pairwise distinct labels.

The conclusion exhibits `a < b < c < d < e`, proves that
`{a,b,c,d,e}` has exactly five elements, and proves that the list of the ten
values

\[
\Phi(\rho x,\rho y,\rho z),\qquad
\{x,y,z\}\in\binom{\{a,b,c,d,e\}}3,
\]

has no duplicates. The ten triples are written out explicitly in increasing
label order. Thus the five-subset and all of its ten scalar triangle values
appear in the statement; the conclusion is not an assumed certificate premise.

Here

\[
\Phi(U,V,W)=UVW+\frac1{UVW}+U+\frac1U+V+\frac1V+W+\frac1W.
\]

This module does not realize these scalars as circumradii, normalize a conic,
choose a sign branch, establish the four-product threshold from a geometric
configuration, or prove a catalogue target. It does not assume that every
individual parameter exceeds one. The four-distinct-parameter product
condition is the exact threshold used in its proofs.

## Exact source and dependency provenance

The underlying argument is the same-fork checkpoint
[SEVEN_ON_A_HYPERBOLA.md](https://github.com/tharunekam/open-math-agents/blob/4a70269a65ca7e854b93d099f917d0bc956a30c7/research/erdos827-continuation/round3/geometry/SEVEN_ON_A_HYPERBOLA.md),
project commit `4a70269a65ca7e854b93d099f917d0bc956a30c7`, Git blob
`cb0f83081cbb4777e828a545c96b1a740669f117`. Credit for the scalar comparison
and seven-label obstruction belongs to that same-repository research.

The finite certificate used by `W08SevenOrder` is pinned at Git blob
`11d0c09dd327603335807f32e00eafa9f565abf7`, JSON SHA256
`1da42f62e7096fc99f6c1404f9be5ee4190d8d0e8606fc860799681c0574e422`.
That module replays its strict cycles as ordinary Lean proofs. This composition
uses its exported theorem, rather than trusting a Python decision tree result.

The only imports are `Mathlib`, `W08ConicOrder`, and `W08SevenOrder`.

| Source | Frozen bytes | SHA256 |
| --- | ---: | --- |
| `W08ConicOrder.lean` | 10,785 | `8781d90ca653bfd80fba90da1b4a099ce4309f6feb56a36ba7a49aee78bec6a3` |
| `W08SevenOrder.lean` | 134,704 | `18a5b7a621e7a5653017fa91dc60f0599db5686c59a69a9e9d46df478334b2ae` |
| `W08ConicSeven.lean` | 14,048 | `3c3642a28777ea828627ffa2fbc955bdd2e814a4587c1673f9ca6a70b7f29a0a` |

Pinned runtime: Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`,
Lean 4.33.1 commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
No original geometry reduction or catalogue solution module is imported here.

The Order dependency row records its targeted repair after actual failed
pass 16. That repair changed four proof fragments while preserving every
mathematical statement and guard. This composition's source bytes are
unchanged. Actual pass 18 compiled the repaired dependency first and used
its fresh output for this module; the exact acceptance record appears below.

## 1. Realizing the certificate's bit masks

The finite certificate uses a function `r : ℕ → ℝ` and the triple mask

\[
2^a+2^b+2^c.
\]

To give this interface a literal scalar meaning, define `Selected n` to be
the labels `i : Fin 7` whose bit in `n` is true, and put

\[
r(n)=\prod_{i\in\operatorname{Selected}(n)}\rho_i
+\frac1{\prod_{i\in\operatorname{Selected}(n)}\rho_i}
+\sum_{i\in\operatorname{Selected}(n)}
 \left(\rho_i+\frac1{\rho_i}\right).
\]

This defines a value at every mask without choosing an ordered triple,
performing an arbitrary lookup, or assuming the existence of a decoder.
Only masks of three distinct labels are used by the certificate.

`selected_triple` proves that such a mask selects exactly `{a,b,c}`. It is
an ordinary `decide` proof of the closed finite statement quantified over
all three `Fin 7` labels, followed by instantiation. No external computation
is substituted for a proof term. The computation is confined to this small
bit-decoding fact; it does not decide the seven-point conclusion or any
real-valued inequality.

`mask_value_eq_phi` then expands the three-element finite product and sum
to prove

\[
\operatorname{Value}(r,a,b,c)=\Phi(\rho_a,\rho_b,\rho_c).
\]

This identity requires only pairwise distinct labels. In particular, it
applies when the apex is not the smallest of the three labels, as needed by
the crossing rule. Phi is symmetric in its arguments, and the mask semantics
do not introduce a spurious order dependence.

## 2. Deriving coordinate order with valid thresholds

The certificate's coordinate premise compares sorted triples
`a < b < c` and `d < e < f` satisfying

\[
a\le d,\quad b\le e,\quad c\le f,
\]

with at least one inequality strict. The proof passes through

\[
(a,b,c)\longrightarrow(a,b,f)\longrightarrow(a,e,f)
\longrightarrow(d,e,f).
\]

Changing the largest remaining coordinate first is necessary to justify the
four-distinct-label hypothesis at every strict step. The fixed and changing
labels in the three applications are:

| Step | Fixed labels | Changing labels | Relevant four-label product |
| --- | --- | --- | --- |
| `c → f` | `a,b` | `c,f` | `ρa * ρb * ρc * ρf` |
| `b → e` | `a,f` | `b,e` | `ρa * ρf * ρb * ρe` |
| `a → d` | `e,f` | `a,d` | `ρe * ρf * ρa * ρd` |

In a strict step, all four labels are distinct. The imported exact variable
difference therefore proves a strict increase. If a changing label equals
its destination, the step uses reflexivity directly; it does not request an
unjustified product threshold with a repeated label.

The middle and final steps use explicit algebraic permutations of Phi to
place the changing argument in the third coordinate. These permutation
identities do not require division cancellation or nonzero assumptions.
Combining the three nonstrict comparisons with the selected strict one gives
the required strict comparison between the original and final triples.

This proves the complete `W08SevenOrder.CoordinateOrder` premise, including
comparisons where the two triples share one or two labels. It does not merely
verify the subset of coordinate edges used in one certificate replay.

## 3. Deriving the exact crossing rule

The finite rule considers `i < j < k < l`, an apex `a` outside those four
labels, and a selected equality

\[
\Phi(\rho_a,\rho_i,\rho_l)=
\Phi(\rho_a,\rho_j,\rho_k).
\]

The four-label premise applied to `a,i,j,k` gives exactly

\[
\rho_a\rho_i\rho_j\rho_k>1,
\]

which is the threshold in `W08ConicOrder.single_crossing`. The ordering of
the scalar parameters follows from strict increase of `ρ`. For every other
eligible apex `b`, that theorem yields

\[
b<a\Longrightarrow
\Phi(\rho_b,\rho_j,\rho_k)<\Phi(\rho_b,\rho_i,\rho_l),
\]

\[
a<b\Longrightarrow
\Phi(\rho_b,\rho_i,\rho_l)<\Phi(\rho_b,\rho_j,\rho_k).
\]

The three-element mask identities transport the selected equality and both
strict conclusions. All eight apex-versus-endpoint disequalities in the
finite certificate's interface are retained. No disequality between `a`
and `b` is added; if the apex labels coincide, neither strict comparison
premise holds.

## 4. The actual five-subset conclusion

With both finite-certificate premises derived, the proof invokes
`W08SevenOrder.exists_five_nodup`. It obtains five strictly increasing labels
and the no-duplicate list of their ten mask values.

Strict order supplies every pairwise label disequality. The source uses these
to prove the five-element Finset cardinality and to rewrite all ten mask
values individually. The final list is exactly

\[
abc,\ abd,\ abe,\ acd,\ ace,\ ade,\ bcd,\ bce,\ bde,\ cde.
\]

These are all ten three-subsets of the displayed five-subset. List `Nodup`
asserts pairwise distinct scalar values, not merely distinct triple labels.
There is no loss of the scalar formula at the theorem boundary.

## Reports, guards, and finite audit

The five mathematical declarations requested for actual dependency reports are
`selected_triple`, `mask_value_eq_phi`, `coordinate_order`, `single_crossing`,
and `exists_five_phi_nodup`. Three guards independently expand all occurrences
of Phi in the coordinate comparison, crossing rule, and final ten-value list.
They retain the full positivity, strict increase, six-disequality four-product
premise, and any selected-equality hypotheses. The final guard has no
coordinate-order, single-crossing, or finite-certificate conclusion as a premise.

A bounded independent audit enumerated:

- all **210** distinct ordered triples, checking their seven-bit selection;
- all **455** strict coordinate comparisons of sorted triples;
- the **980** strict individual steps used across those comparisons, checking
  that each invokes four distinct labels;
- all **315** eligible apex/endpoints configurations, checking the exact
  four-distinct threshold and three-distinct mask conditions;
- the final list, confirming it contains exactly the ten three-subsets.

These audits catch transcription and threshold errors. They are not evidence
of Lean compilation. The source contains only the three stated imports,
eight root-qualified report commands, and no prohibited proof token or
declaration. No active request, checker, worker branch, ownership record, or
remote reference is changed by this module.

Independent read-only review of the exact source found no concrete
mathematical, interface, or guard blocker. The reviewer checked the reversed
disequality orientations in the middle and final coordinate steps, the
equal-coordinate cases, the exact apex threshold and crossing projections,
the finite sum/product realization, all ten mask rewrites, the five-set
cardinality proof, and the expanded guard hypotheses. The closed finite
`decide` proof and all other elaboration remain actual compiler obligations.

Actual pass 18 checked `W08ConicOrder`, `W08SevenOrder`, and this exact
composition, with all required reports and fresh dependency objects. That
success certifies the explicit scalar theorem above. Its translation to
actual conic geometry remains a separate proof obligation.

## Actual pass 18 acceptance

[Run 46376497634](https://github.com/tharunekam/open-math-agents/actions/runs/46376497634)
checked project commit `8e69424b810b2ce7356790912765a642ab670932`.
Artifact `15357360128` is 724,190 bytes with verified ZIP SHA256
`1268ef2a3cf3ff069d85f1936f3b9bb979ad7fcb27e13ed60b42beb12ee4ccda`.
The exact source, full log, compiled object, and all eight dependency maps
were read and independently hashed before this notes update.

| Evidence | Recorded value |
| --- | --- |
| Source SHA256 | `3c3642a28777ea828627ffa2fbc955bdd2e814a4587c1673f9ca6a70b7f29a0a` |
| Source size | 14,048 bytes |
| Status | `kernel_checked`, foundation stage |
| Compiler exit and elapsed time | `0`, no timeout, 4.429 seconds |
| Required and accepted reports | 8 |
| Produced `.olean` SHA256 | `0a53053cc1a217310ce1e7e4bf60f73572b30bba8526b8ed390bd2370e7e254e` |
| Full log SHA256 | `5eef09045516ef2ea22f3f0db07567006d4b4a4e069d40e22392a8aa895da17b` |
| Prepared manifest SHA256 | `abffc6aba0b2b8121b2c155cb978209503fcaf04ba81ff3ff388c9185ff58133` |
| Runtime environment SHA256 | `5f64a87bd5bd0fe951179670bcb4745957279c9f1a2edfc76340a4193f78695f` |

All five mathematical declarations and all three guards report exactly
`propext`, `Classical.choice`, and `Quot.sound`. The full module log contains
the eight expected reports and no compiler errors or warnings. The source
was unchanged, and its closed finite bit-decoding proof was checked by the
actual compiler as part of this acceptance.

Both imports passed in the same run: Order with twelve reports and SevenOrder
with six. The three-module batch therefore accepted all twenty-six reports.
No successful Lean source changed during this notes update. This establishes
the displayed conditional scalar five-subset theorem, without asserting a
geometric realization, a cardinality cap, or a catalogue closure.
