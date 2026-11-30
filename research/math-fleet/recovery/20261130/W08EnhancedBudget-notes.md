# W08 enhanced budgets and conditional hyperbola arithmetic

Date: 2026-11-30 UTC. Status: **the complete source, including the three appended hyperbola theorems and three new guards, passed the actual ninth hosted compiler run and all eighteen expected axiom checks**. The original checked base is the first 7,319 bytes, SHA256 `c4bf504f83da7d054153ce199fbd661bd2311ac8374a76c2cfd75d37f9c83efe`; that complete byte prefix is preserved. The full checked source has SHA256 `a66840657ec554ab05daf541fd2affc445781f42b5f41695d5bb959ab9c0f2e4`. This pure Mathlib module imports no draft geometry. The cycle bounds, counting budgets, and interpretation of `N` remain explicit inputs. It does not prove a catalogue target or a new solution of the known one-dense branch.

The first sections document the unchanged checked base. The later section “New conditional hyperbola extension” documents the appended source separately. In particular, the new `29/7` disjunction is an explicit hypothesis, not a geometric claim established by this arithmetic file.

## Result and scope

Combining the original fan-cycle budget with `I ≤ 33*d22` gives

\[
45288+19\delta+226d_4\le EX+82d_{22}.
\]

Together with the coefficient-12 collision budget

\[
23310+21\delta+50d_{22}+238d_4\le EX,
\]

this implies the integer lower bound **`31660 ≤ EX`**. Consequently, the additional supplied bound `EX ≤ 864*N` forces **`37 ≤ N`**.

The lower bound is sharp for the displayed arithmetic relaxation: the concrete natural-number assignment below satisfies the original primitive inequalities, the new cycle cap, the additional weighted inequalities, and `EX = 31660`. Thus these inequalities alone still have a feasible model. That model is not a planar point configuration and says nothing about geometric realizability.

## The new fan budget

Write the original eliminated fan residual and the proposed cycle-cap residual as integer expressions:

```text
F0 = EX + 4*I - 45288 - 19*delta - 50*d22 - 226*d4
L  = 33*d22 - I.
```

Both are nonnegative under their respective hypotheses. The exact coefficient identity is

```text
F0 + 4*L = EX + 82*d22 - 45288 - 19*delta - 226*d4.
```

All subtraction in these explanatory certificates takes place in the integers, not truncated natural-number subtraction. The Lean statements use natural-number inequalities directly.

The source provides both `fan_budget_of_cycle_cap`, taking the already eliminated fan budget, and `fan_budget_from_counts`, taking the original primitive assumptions:

```text
389277 ≤ E + 25*d
2*E + 6*A ≤ 303030 + EX + 24*d4 + 4*I
A = 2*d + 2*d22 + 10*d4
A + delta ≤ 22644
I ≤ 33*d22.
```

For the primitive version, define

```text
S = E + 25*d - 389277
F = 303030 + EX + 24*d4 + 4*I - 2*E - 6*A
C = 22644 - A - delta
Z = A - 2*d - 2*d22 - 10*d4.
```

Then `Z = 0`, the other displayed inequality residuals are nonnegative, and

```text
2*S + F + 19*C + 25*Z + 4*L
  = EX + 82*d22 - 45288 - 19*delta - 226*d4.
```

No geometric premise is silently discharged by either arithmetic theorem.

## Why the integer threshold is 31660

All variables are natural numbers, so the deficit and four-block terms may be dropped when deriving a uniform lower bound. Split on `d22 ≤ 166`.

- If `d22 ≤ 166`, the enhanced fan budget gives `EX ≥ 45288 - 82*166 = 31676`.
- Otherwise `d22 ≥ 167`, and the collision budget gives `EX ≥ 23310 + 50*167 = 31660`.

The smaller of these two branch bounds is 31660. This is an integer argument: the real-valued intersection occurs at `d22 = 166.5` and `EX = 31635`, which does not give the sharper natural-number threshold.

For the dense-count consequence, `864*36 = 31104 < 31660`, so `EX ≤ 864*N` rules out every `N ≤ 36`. The theorem does not identify `N` with a geometric object; that identification and its associated cap must be supplied by the application.

## Conditional one-dense cross-check

Assume additionally `EX ≤ 31968`. Define integer residuals

```text
B = EX - 23310 - 21*delta - 50*d22 - 238*d4
H = EX + 82*d22 - 45288 - 19*delta - 226*d4
D = 31968 - EX.
```

The exact identity

```text
82*B + 50*H + 132*D = 43956 - 2672*delta - 30816*d4
```

proves

\[
2672\delta+30816d_4\le43956.
\]

Nonnegativity and integrality imply `delta ≤ 16`, because `2672*17 = 45424 > 43956`, and `d4 ≤ 1`, because `30816*2 = 61632 > 43956`. This is a cross-check on the arithmetic under the existing one-dense cap. It is not a new solution of that previously known geometric branch, and no sharpness claim is made for these two individual upper bounds.

## Exact feasible witness

The assignment is

| Variable | Value |
|---|---:|
| E | 110402 |
| d | 11155 |
| A | 22644 |
| d22 | 167 |
| d4 | 0 |
| EX | 31660 |
| delta | 0 |
| I | 5495 |
| E1 | 265424 |
| N | 37 |

An independent Python calculation executed in this workspace verified the following residuals exactly:

| Constraint residual | Value |
|---|---:|
| `E + 25*d - 389277` | 0 |
| `279720 + EX + 12*d4 - 2*E - 4*A` | 0 |
| `303030 + EX + 24*d4 + 4*I - 2*E - 6*A` | 2 |
| `A - 2*d - 2*d22 - 10*d4` | 0 |
| `22644 - A - delta` | 0 |
| `33*d22 - I` | 16 |
| `EX - 23310 - 21*delta - 50*d22 - 238*d4` | 0 |
| `EX + 82*d22 - 45288 - 19*delta - 226*d4` | 66 |
| `46*d + E1 - 778554` | 0 |
| `803862 - E1 - 18*delta` | 538438 |
| `31968 - EX` | 308 |
| `864*N - EX` | 308 |

The full witness, all ten assigned values, and all these inequalities also appear as the explicit statement of `arithmetic_witness` and its independent guard. The source proof uses `norm_num`; both declarations passed the actual hosted compiler with allowed-axiom reports in the checked base.

This compact Python certificate reproduces the numerical checks without importing project code or accessing any network:

```python
E, d, A, d22, d4, EX, delta, I, E1, N = (
    110402, 11155, 22644, 167, 0, 31660, 0, 5495, 265424, 37
)
residuals = [
    E + 25*d - 389277,
    279720 + EX + 12*d4 - 2*E - 4*A,
    303030 + EX + 24*d4 + 4*I - 2*E - 6*A,
    22644 - A - delta,
    33*d22 - I,
    EX - 23310 - 21*delta - 50*d22 - 238*d4,
    EX + 82*d22 - 45288 - 19*delta - 226*d4,
    46*d + E1 - 778554,
    803862 - E1 - 18*delta,
    31968 - EX,
    864*N - EX,
]
assert all(r >= 0 for r in residuals)
assert A == 2*d + 2*d22 + 10*d4
assert EX == 31660 and N == 37
assert 45288 - 82*166 == 31676
assert 23310 + 50*167 == 31660
assert 82*21 + 50*19 == 2672
assert 82*238 + 50*226 == 30816
assert 132*31968 - 82*23310 - 50*45288 == 43956
```

## Provenance and validation boundary

The original arithmetic hypotheses and constants come from [the pinned W08 CollisionBudget source](https://github.com/tharunekam/open-math-agents/blob/9022c04362ddea54f83818720ab39cf3251986c7/research/math-fleet/workers/w08/erdos827/CollisionBudget.lean), Git blob `9bb6440afaf9b962473406ef884e4c22fd0778ea`. Its exact expanded guard types and independent coefficient certificates were inspected in the existing recovery packet. The new module imports only Mathlib; the project pin is `0df444a360eaa60ab8c11dca51a86af692955474`, with Lean `4.33.1`.

The original six mathematical declarations and six independently written expanded guards passed [run 46357431272](https://github.com/tharunekam/open-math-agents/actions/runs/46357431272), with compiler exit zero and all twelve expected axiom reports. The preserved evidence log is `hosted/evidence/46357431272/W08EnhancedBudget.log`. The same base also passed [run 46361402765](https://github.com/tharunekam/open-math-agents/actions/runs/46361402765). These successful checks concern only the exact `c4bf...` prefix, not the additions below.

All natural-number binders use `_root_.Nat`. There are no proof holes, replacement arithmetic definitions, imported draft geometric bounds, or external actions in this module. The current combined source has nine mathematical declarations, nine expanded guards, and eighteen root-qualified axiom-print commands. The appended six declarations have not yet been compiled or axiom checked.

The proposed cycle bound and the bridge from the geometric problem to every displayed numerical hypothesis still require their own checked proofs. The abstract witness shows why proving these arithmetic statements alone cannot close the catalogue target.

## New conditional hyperbola extension

The new theorem `hyperbola_budget_weighted` takes these explicit natural-number hypotheses, writing `t=d22`, `q=d4`, and `delta=deficit`:

```text
23310 + 21*delta + 50*t + 238*q ≤ EX
45288 + 19*delta + 50*t + 226*q ≤ EX + 4*I
P ≤ t
I ≤ 29*P OR I ≤ 33*min(P,153) + 7*(P-153).
```

The subtraction `P-153` is truncated natural subtraction. The conclusion is

\[
32742 + 19\delta + 226q \le EX.
\]

The disjunction is stronger than the original pinned `31/9` statement. An independent mathematical review of [the pinned hyperbola source](https://github.com/tharunekam/open-math-agents/blob/9022c04362ddea54f83818720ab39cf3251986c7/proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1.H3.lean), Git blob `038270f2f0f784441c5e29905911ccc56f85c6d0`, found that the numerical hypotheses in its `key` theorem are used only to obtain five common points. An apex-count sum of at least 38 suffices for that step. A threshold split at 30 and 8 then gives the proposed `29/7` disjunction. This source-level mathematical observation is not a checked geometric theorem in the present module. The new arithmetic theorem keeps the entire improved disjunction as an assumption.

### First disjunct

If `I ≤ 29*P`, the support bound gives `I ≤ 29*t`. The fan inequality therefore gives

\[
EX \ge 45288+19\delta-66t+226q.
\]

Here and in the explanatory rearrangements below, subtraction is ordinary integer subtraction. The Lean statement and proof use natural-number inequalities without introducing those signed residuals.

If `t ≤ 189`, the fan inequality gives `EX ≥ 32814+19*delta+226*q`. If `t ≥ 190`, the base inequality gives `EX ≥ 32810+21*delta+238*q`. Both imply the asserted weighted threshold. The exact unweighted minimum for this first branch is 32810, at `t=190`; the weaker uniform constant 32742 is determined by the second branch.

### Second disjunct

If `P ≤ 153`, the truncated tail vanishes and `min(P,153)=P`. Combining the fan inequality with `P≤t` gives

\[
EX \ge 32742+19\delta+226q
       +50(t-P)+82(153-P).
\]

If `P ≥ 153`, write the cap as `I ≤ 7*P+3978`. The analogous bound is

\[
EX \ge 32742+19\delta+226q
       +50(t-P)+22(P-153).
\]

All additional terms in the applicable case are nonnegative. The Lean proof splits at 153, rewrites the minimum explicitly, and uses `Nat.sub_add_cancel` in the upper case, so natural subtraction cannot silently be treated as signed subtraction.

### Dense-count consequence

`hyperbola_dense_count_ge_38` takes the same four hypotheses and the additional supplied cap `EX ≤ 864*N`. Since `864*37=31968<32742`, it proves `38 ≤ N`. It does not choose a coloring or identify `N` geometrically.

As a mathematical consequence, the special case `N=38` gives `EX≤32832`, hence `19*delta+226*q≤90`. Therefore `q=0` and `delta≤4`. These are consequences of the explicit arithmetic premises, not new geometric assumptions.

## Exact feasible witness for the stronger scalar constraints

`hyperbola_scalar_witness` and its independent guard give:

| Variable | Value |
|---|---:|
| E | 110052 |
| d | 11169 |
| A | 22644 |
| d22 | 153 |
| d4 | 0 |
| EX | 32742 |
| delta | 0 |
| I | 5049 |
| P | 153 |
| E1 | 264780 |
| N | 38 |

An independent exact Python calculation verified these residuals:

| Constraint residual | Value |
|---|---:|
| `E + 25*d - 389277` | 0 |
| `279720 + EX + 12*d4 - 2*E - 4*A` | 1782 |
| `303030 + EX + 24*d4 + 4*I - 2*E - 6*A` | 0 |
| `A - 2*d - 2*d22 - 10*d4` | 0 |
| `22644 - A - delta` | 0 |
| `d22 - P` | 0 |
| `33*d22 - I` | 0 |
| `33*min(P,153) + 7*max(P-153,0) - I` | 0 |
| `EX - 23310 - 21*delta - 50*d22 - 238*d4` | 1782 |
| `EX + 4*I - 45288 - 19*delta - 50*d22 - 226*d4` | 0 |
| `EX - 32742 - 19*delta - 226*d4` | 0 |
| `E1 - 2*E - 4*d` | 0 |
| `46*d + E1 - 778554` | 0 |
| `803862 - E1 - 18*delta` | 539082 |
| `864*N - EX` | 90 |

The first hyperbola disjunct fails: `29*P-I=-612`. This is permitted because the premise is a disjunction; the second disjunct holds exactly. The witness theorem explicitly includes `¬ I≤29*P` to make this distinction reviewable. It does not include the old one-dense cap `EX≤31968`, which this assignment does not satisfy.

The witness establishes sharpness only for the listed scalar relaxation. It is not a planar realization and does not assert an exact decomposition of EX into individual dense-class contributions.

That distinction matters here. If one additionally proves the geometric counting identity `EX = Σ m*(m-12)` over the actual dense classes, with `13≤m≤36`, then `N=38` and `EX≥32742` force every class to have at least 35 members and at most one class to have 35. Indeed, a 34-class loses 116 from the maximum 864, and two 35-classes lose 118, both greater than the total permitted deficit 90. The only possible EX values at that additional level are 32832 (all classes of size36) and 32773 (one of size35 and 37 of size36). Thus the exact value32742 in the formal scalar witness is not an assertion of compatibility with that stronger counting identity.

The scalar constraints remain feasible even after adding that numerical class-size decomposition: leave every other displayed variable unchanged, set `EX=32773`, and take class sizes `37×36` plus `1×35`. The fan slack becomes31, the coefficient-12 slack1813, and the dense-cap slack59. This remains only a numerical relaxation; it does not construct a common geometric coloring or a planar point set.

## New guards, frozen bytes, and remaining boundary

The three new expanded guards are `hyperbola_weighted_exact`, `hyperbola_dense_count_exact`, and `hyperbola_witness_exact`. They spell out the same natural domains, complete budgets, support bound, improved disjunction, and exact witness values. None derives its specification from a candidate theorem type.

- Combined source: `W08EnhancedBudget.lean`, 12,895 bytes.
- Combined SHA256: `a66840657ec554ab05daf541fd2affc445781f42b5f41695d5bb959ab9c0f2e4`.
- Original checked prefix: first 7,319 bytes, SHA256 `c4bf504f83da7d054153ce199fbd661bd2311ac8374a76c2cfd75d37f9c83efe`, unchanged byte for byte.
- Reports verified for the combined source: 18, comprising the 12 original reports and 6 new reports.
- New appended declarations: passed with the complete exact source in run 46364471596.

Earlier repair runs intentionally retained the checked old source from its saved artifact; those results did not validate the later additions. [Run 46364471596](https://github.com/tharunekam/open-math-agents/actions/runs/46364471596) then checked the full 12,895-byte source at the exact combined hash above. The recorded Lean exit code is 0, elapsed time 6.084 seconds, no timeout, `source_unchanged: true`, and status `kernel_checked`.

All eighteen expected declarations produced allowed-axiom reports. The arithmetic bounds and their guards use `propext` and `Quot.sound`; the two scalar witnesses and their corresponding guards also use `Classical.choice`. No report contains `sorryAx` or another forbidden axiom. The complete checked `.olean` has SHA256 `f6a1a6672977f826b640713bf0ac6f5f7bd96e6a24357c1865f539e1a9e34697`.

Durable evidence is under `hosted/evidence/46364471596/`. The exact EnhancedBudget log SHA256 is `b12ae4007f73072c8cfe06c5f497c331c80d6b1fa89109e58346d30cb217a095`; its `checks.json` record binds the source, output, log, prepared manifest, and actual toolchain environment. This status update changes no Lean source bytes. The checked extension remains conditional arithmetic: it supplies no geometric bridge or catalogue solution.
