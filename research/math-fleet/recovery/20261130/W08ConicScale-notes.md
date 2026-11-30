# Exact radius scale for the scalar Phi expression

## Status and scope

**Update: the exact source below passed the hosted kernel check in pass 20,
with all eight reports accepted.** The recorded success evidence is appended
at the end of this note; earlier validation wording describes the initial
precompile state.

`W08ConicScale.lean` supplies a pure scalar bridge from
the rational squared-radius expression on `xy = κ` to the Phi expression
used by `W08ConicOrder` and `W08ConicSeven`. Its only imports are `Mathlib`
and `W08ConicOrder`. There is no geometric import, circle assertion, common
conic assumption, finite-set conclusion, or catalogue declaration.

The exact factor is

\[
\boxed{\displaystyle
S_\kappa(a,b,c)=\frac{|\kappa|}{4}\,
\Phi\!\left(\frac{a^2}{|\kappa|},
            \frac{b^2}{|\kappa|},
            \frac{c^2}{|\kappa|}\right)}.
\]

All four parameters `κ,a,b,c` are explicitly nonzero. Both signs of `κ`
are allowed. The scale is positive and therefore preserves equality and
strict order. A separate adapter handles actual nonnegative real radii
only when the caller supplies their squared-formula equalities explicitly.

Current source: **7,961 bytes**, 168 lines, SHA256
`4d7f86b40b11710bbd0a857401ceec83e410db6a1f1cba6a1aadd3ada5dd53b9`.
Eight reports are requested: four mathematical declarations and four
independently expanded guards.

## Exact formulas and derivation

The source defines

\[
S_\kappa(a,b,c)=
\frac{(a^2b^2+\kappa^2)(a^2c^2+\kappa^2)(b^2c^2+\kappa^2)}
 {4\kappa^2a^2b^2c^2}.
\]

This is literally the rational expression in
`W08ConicRadius.radiusSq`. Its appearance here is an algebraic definition;
the geometric correctness of that expression is supplied by the separate
radius module and its distinct-parameter theorems.

Put

\[
u=|\kappa|>0,
\qquad A=a^2/u,\quad B=b^2/u,\quad C=c^2/u.
\]

Then `κ² = u²` and each numerator factor becomes

\[
a^2b^2+\kappa^2=u^2(AB+1).
\]

The three numerator factors contribute `u⁶`, while the denominator is

\[
4\kappa^2a^2b^2c^2=4u^5ABC.
\]

After cancellation the remaining expression is

\[
\frac u4\,
\frac{(AB+1)(AC+1)(BC+1)}{ABC}.
\]

Expanding the last quotient gives exactly

\[
ABC+\frac1{ABC}+A+\frac1A+B+\frac1B+C+\frac1C=\Phi(A,B,C).
\]

Thus the factor is `|κ|/4`, not a sign-dependent multiple. The formal proof
first rewrites `κ²` as `|κ|²`, then clears only denominators covered by the
explicit nonzero hypotheses and normalizes the resulting polynomial identity.

The source also proves

\[
0<|\kappa|/4,
\qquad 0<a^2/|\kappa|.
\]

No assertion that an individual original parameter is positive is required.
Squaring and division by `|κ|` produce the positive normalized scalar.

## Equality and strict-order transport

For two parameter triples sharing the same nonzero `κ`, let

\[
P=\Phi(a^2/|\kappa|,b^2/|\kappa|,c^2/|\kappa|),
\qquad
Q=\Phi(d^2/|\kappa|,e^2/|\kappa|,f^2/|\kappa|).
\]

All six original parameters are explicitly nonzero. The shared positive
scale gives both equivalences:

\[
S_\kappa(a,b,c)=S_\kappa(d,e,f)\quad\Longleftrightarrow\quad P=Q,
\]

\[
S_\kappa(a,b,c)<S_\kappa(d,e,f)\quad\Longleftrightarrow\quad P<Q.
\]

The equality proof cancels the nonzero left factor; the strict comparison
uses the pinned library equivalence for a **positive left multiplier**.
It does not assume multiplication by arbitrary reals preserves strict order.
The implementation uses `mul_lt_mul_iff_of_pos_left`, matching the exact
pinned API inspected while repairing ConicOrder's actual pass 16 diagnostics.

## Adapter for nonnegative radii

The public adapter accepts real numbers `r,s` with

\[
r\ge0,\quad s\ge0,\quad
r^2=S_\kappa(a,b,c),\quad s^2=S_\kappa(d,e,f).
\]

It concludes

\[
r=s\Longleftrightarrow P=Q,
\qquad r<s\Longleftrightarrow P<Q.
\]

Both nonnegativity premises matter: equality of squares alone cannot
distinguish a nonzero number from its negative. The proof uses the pinned
square/absolute-value equivalences, simplifies absolute values only with
the supplied nonnegativity hypotheses, and composes with the squared-formula
comparison. It does not choose a square-root branch without justification.

The squared-formula assumptions are also essential at this interface.
No theorem here derives them from an arbitrary `r`, a named circumradius,
or an unproved geometric correspondence. A later geometric bridge can supply
them from the separately checked original-circle statements.

## Repeated parameters and the geometric boundary

The algebraic identities remain valid when parameters within or across the
two triples repeat, provided none is zero. This is deliberate: rational
expressions do not require the corresponding point sets to contain three
distinct points.

An actual triangle interpretation has additional obligations. It must show
the normalized points have three distinct nonzero parameters and that their
actual circle radius has the displayed square. Those hypotheses are retained
in `W08ConicRadius`; this scalar module neither removes them from that
development nor silently provides them.

Likewise, `t ↦ t²/|κ|` identifies `t` and `-t`. Its positivity does not
establish injectivity or strict order on an arbitrary parameter family.
Selecting an appropriate sign branch and proving the ordering and four-label
product thresholds required by ConicSeven remain separate steps.

The nonzero parameter assumptions cannot all be omitted under totalized
division. For instance, a zero first parameter makes the original rational
expression zero, while the normalized Phi expression can retain positive
terms from the other two nonzero parameters.

## Public interface and expanded guards

| Mathematical declaration | Content |
| --- | --- |
| `normalization_positive` | Positive scale and positive normalized scalar |
| `squared_radius_eq_scaled_phi` | Exact rational identity with factor `|κ|/4` |
| `squared_radius_comparison` | Equality and strict-order equivalences for two squared expressions |
| `nonnegative_radius_comparison` | Equality and strict-order equivalences for nonnegative radii with supplied squared-formula identities |

The four guards preserve each corresponding statement. The latter three
write out the complete rational radius expression and all eight terms of
Phi. Local lets abbreviate only the explicit normalized quotients and their
fully written rational expressions; they do not call candidate definitions
in the guard specifications. The radius adapter guard repeats both actual
squared-formula assumptions and both nonnegativity assumptions explicitly.

## Provenance and inspected primary APIs

The scalar Phi expression follows the same-fork checkpoint
[SEVEN_ON_A_HYPERBOLA.md](https://github.com/tharunekam/open-math-agents/blob/4a70269a65ca7e854b93d099f917d0bc956a30c7/research/erdos827-continuation/round3/geometry/SEVEN_ON_A_HYPERBOLA.md),
project commit `4a70269a65ca7e854b93d099f917d0bc956a30c7`, Git blob
`cb0f83081cbb4777e828a545c96b1a740669f117`. Its order formalization is imported
from `W08ConicOrder`, repaired source SHA256
`8781d90ca653bfd80fba90da1b4a099ce4309f6feb56a36ba7a49aee78bec6a3`.

The squared-radius expression is copied exactly from the new recovery
`W08ConicRadius.radiusSq` definition at source SHA256
`f4fc99c74b3cb1d3a866438682e34ac508d02ccd6aa82c9187ebd30a8ed42280`.
That definition is unchanged in its pass 15 repair at SHA256
`84253eba8ad0137e46b4701a82ad91554ced63d677e35d581fa35884e1d5cd82`.
No proof or geometric declaration from Radius is imported into this foundation module.
The scale derivation and comparison composition are new recovery work.

Runtime pin: Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`,
Lean 4.33.1 commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
The exact pinned public sources inspected for this implementation include:

- [Algebra/Order/Ring/Abs.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Order/Ring/Abs.lean),
  blob `06a4434d33bfe7820491a24053dddbcc7588a390`, for `sq_abs`,
  `sq_eq_sq_iff_abs_eq_abs`, and `sq_lt_sq`.
- [Algebra/Order/GroupWithZero/Defs.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Order/GroupWithZero/Defs.lean),
  blob `40e8ee9d4c90cd7de002282692c26aff90da3ac2`, for the positive-left-factor
  comparison equivalence and its exact orientation.
- [Algebra/GroupWithZero/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/GroupWithZero/Basic.lean),
  blob `b645df61d0cab8996f9f949357ac218e7ddb0b1c`, for the cancellation API.

## Validation and next gate

Independent symbolic algebra reduced the complete scale-identity difference
exactly to zero. Six exact rational examples covering both signs of `κ`,
mixed-sign parameters, and repeated parameters also satisfy the identity.
A separate reviewer independently derived the `u⁶/(4u⁵)` factor and verified
the sign and nonnegative-radius requirements.

The same reviewer then read the exact final source and all four guards,
checking the absolute-square rewrite, positive-factor cancellation,
nonnegative square-to-radius equivalence composition, and the explicit
formula premises. No concrete mathematical, interface, or guard blocker
was found. This review is not a compiler acceptance claim.

The source passes the prohibited-token/declaration scan and contains exactly
eight root-qualified report commands. These checks and symbolic calculations
do not establish Lean elaboration or kernel acceptance. The next gate is a
fresh Mathlib foundation run of the repaired Order dependency and this exact
source, with all twenty combined reports accepted. Existing pending sources,
active requests, verifier rules, worker ownership, and remote references are
unchanged by this new module.

## Pass 20: actual hosted kernel acceptance

The exact source above passed in
[run 46382232266](https://github.com/tharunekam/open-math-agents/actions/runs/46382232266),
job `141726194458`, at review commit
`adae57d93d3ade29966cfa28c8b52bbde7b6b58f`, attempt 1.
The complete three-module batch accepted all 28 reports: Order's 12 reports,
this module's eight, and Selection's eight. Order was a necessary unchanged
dependency; its repeated acceptance is not a new mathematical result.

The downloaded artifact and its receipt identify artifact `15359457118`,
565,173 bytes, ZIP SHA256
`0dd46b00e1fb49bd40ef66e891c991d90c0039d98aad3c4de516e3b8033b0257`.
The extracted source, complete module log, compiled output, check record,
stage manifests, and compiler-environment record were read and reconciled.
The extracted source is byte-for-byte equal to the unchanged local Lean file.

| Item | Observed result |
|---|---|
| Source and audit SHA256 | `4d7f86b40b11710bbd0a857401ceec83e410db6a1f1cba6a1aadd3ada5dd53b9` |
| Lean exit / timeout / elapsed | `0` / `false` / `6.805 s` |
| Required reports accepted | `8`, including all four expanded guards |
| Compiled `.olean` SHA256 | `f743beabb6f14b8c3b012a2ea58b12d819b01a7e871a95de325485bf6e02e5f1` |
| Complete log SHA256 | `e7d86832628dcc1179d1252dfc15df63f71a87bb7c8325c8981efed7e723cf78` |
| Prepared request evidence SHA256 | `fd9afb7e8af706b08f3183e9a2722bec9a1dd17db3e03bb073177ae1dff284c9` |
| Compiler environment SHA256 | `4091ac5c43622d04c5615b97c4495651b76f424457f1024f27e137be293267fc` |

Every required declaration reported exactly `propext`, `Classical.choice`,
and `Quot.sound`. The complete log contains one style-only warning about
an unnecessary tactic sequencing operator and no elaboration errors.
The runtime pins are the unchanged Lean and Mathlib revisions listed above.

This acceptance establishes the stated scalar scale and comparison lemmas,
including their expanded guards. It does not independently invoke the
kernel outside this hosted run, close a catalogue obligation, supply a
geometric realization, or prove a conic cardinality cap. The original
`UNCOMPILED` comment in the Lean source is retained to preserve the exact
checked bytes; this appended evidence records its subsequent status.
