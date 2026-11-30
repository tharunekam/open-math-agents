# Bounded next-target discovery

Recorded 2026-11-30 00:36:00 UTC; read-only work for w01. No proof development, target
claim, remote write, Lean execution, or official verification was performed.

## Result

**No practically viable new target was found in this bounded search.** Sixteen
tractable-looking w01 obligations already have exact proof files on pinned
upstream main. Five missing root proof files lead to deep existing reductions;
the two actual w01 leaves examined retain the original analytic input. They are
restart leads, not recommendations to claim or assertions of availability.

This run did not re-audit the prior Green65 or Green35 exclusions. It screened
the first 320 catalog rows marked known, ordered by declared difficulty, in two
bounded groups. Thirty w01 IDs were found using the full SHA256 integer modulo
10. Twenty-one roots were checked for exact proof files; nine remaining w01 IDs
were left uninspected once the bounded search showed no easy candidate. The
catalog difficulty score did not reliably track formalization effort.

## Source pins

- Upstream main: [e191f84ed55c2358d609a1160837cbc1397e06bd](https://github.com/lefttosolve2/open-math-agents/commit/e191f84ed55c2358d609a1160837cbc1397e06bd).
- Catalog blob: `dfdf3b5d704e110e83e6559721093cfcd7b338d3`; SHA256
  `ecb4877fc0a9c2e52f39d7cc76260a4a6370ce9fb2335839422d1422086a357f`. The live file blob was reconfirmed
  unchanged before reusing the prior exact-content hash.
- Formal-conjectures: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- Reductions tree: `9589e896ba2528e1cc8b440d6114bdbd69128b84`, with
  `truncated: false`. The contents-directory endpoint returned only 1,000
  entries; this partial listing was replaced by the complete Git-tree read.

## New exact-proof exclusions

The following exact paths `proofs/<id>.lean` exist on the pinned main. This is
an existing-contribution exclusion, not a fresh kernel or official verification.
All rows have full target hashes with residue zero in DISCOVERY.json and
OWNERSHIP.log.

| Exact target ID | Main proof blob SHA |
|---|---|
| `Erdos556.erdos_556.variants.odd_lower_bound` | `199c9e59778dc23f9265673a37a75933c2d41537` |
| `Erdos672.erdos_672.variants.oblath` | `57d285245fbea201d55d72f35e4b7d351e78a425` |
| `Erdos617.erdos_617.variants.r2` | `e9ac0878b2032a16c582f424d99a4c6328177ad5` |
| `Erdos292.erdos_292.variants.two_mul` | `b57275a606679df0b065106fd3da51af0a851d28` |
| `Erdos507.erdos_507.variants.lower_erdos` | `87d5237774036359e8efd65d950fc265f842b987` |
| `Erdos507.erdos_507.variants.upper_trivial` | `5492e114941f34a4b967276b5eaf94fdc8c10de0` |
| `Bugeaud53.problem_10_53.variants.uncountable` | `fe2c2b5737ae93ff03bfc81d5f5db12eb39ea4c2` |
| `Erdos1000.erdos_1000.variants.liminf_eq_zero` | `1af4c469d57feb918dde7e17aecd5e69879f96d1` |
| `Erdos1084.erdos_1084.variants.triangular_optimal_d2` | `593ee5400e5988a593eff79994342d32db191580` |
| `Erdos1186.erdos_1186.variants.probabilistic` | `920cf5e0e008d2de88c3b9c708f138f9d8920549` |
| `Erdos200.erdos_200.variants.upper` | `bd700997456ccb6da37a7aa9b42996a524e23dff` |
| `Erdos245.erdos_245.variants.two` | `e599ba8a4e6bae805d7bb305e32aea7b132a70d0` |
| `Erdos302.erdos_302.variants.lower_five_eighths` | `0b86e29c5c6cc4a0b928beb5f9126ac3214e6a9c` |
| `Erdos329.erdos_329.variants.lower_bound` | `7b38c16806db3e23f05cb7982ed29e987a7f8c71` |
| `Erdos338.erdos_338.variants.squares` | `2bde06fb0f1586c98307a82c2e74d9245b1b21b6` |
| `Erdos373.erdos_373.variants.of_lower_bound` | `3fa257ad5d1c55182e3412eb1a2a7355a1787b14` |

## Five missing roots were not treated as free targets

The exact proof lookups for the Baker–Harman–Pintz gap bound, Gallagher's
prime-plus-powers-of-two density theorem, AGP infinitude of Carmichael numbers,
Blomer–Granville squarefull-sum asymptotics, and Heath-Brown's sums of three
powerful numbers returned explicit GitHub 404 / NOT_FOUND at the pinned main.
All five have existing merged reductions. Absence of a root proof file alone
says nothing conclusive about reduction closure, current site status, claims,
external formalizations, or AGY work.

The analytic burdens exposed by those reductions remain substantial:

- BHP: positive von-Mangoldt mass uniformly in intervals of length comparable to
  `a^0.525`; the finite tent inequality and prime extraction are separate.
- Gallagher: averaged off-diagonal prime correlations over binary shifts; the
  elementary second-moment and parity transfer are already implemented.
- AGP: the quantitative prime reservoir and product-one threshold; the
  elementary subset count is explicitly identified as already supplied in the
  source reduction.
- Blomer–Granville: the genuine upper and lower representation counts; combining
  their constants is already implemented.
- Heath-Brown: a weak prime-progression estimate and a uniform ternary
  local-to-global theorem for logarithmically growing coefficients; the finite
  local tests and conversion to powerful summands are already implemented.

## Two exact w01 restart leads

### BHP short-interval mass

ID:
`CramerConjecture.cramer_conjecture.variants.baker_harman_pintz.R1.H1.R1.H1`.
Full target SHA256:
`4c0ea81c9c4c25d2c6cd6ae762ecb363ecbeb7432028096717ec5d39b4a97616`.

[Exact merged source](https://github.com/lefttosolve2/open-math-agents/blob/e191f84ed55c2358d609a1160837cbc1397e06bd/reductions/CramerConjecture.cramer_conjecture.variants.baker_harman_pintz.R1.H1.R1.lean),
blob `945460178d1ff7392be9766048fe906f6a5c1b8c`:

```lean
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ a : ℕ in atTop,
    let h := ⌈2 * (a : ℝ)^(0.525 : ℝ)⌉₊
    c * h ≤ ∑ k ∈ Ico (a+h-h/2) (a+h+h/2), (Λ k : ℝ)
```

Here Lambda is Mathlib's von Mangoldt function. The interval endpoints use
natural-number division and subtraction, so an imported real-interval theorem
would need exact endpoint and rounding work. Parent reductions were confirmed
merged through [#4537](https://github.com/lefttosolve2/open-math-agents/pull/4537)
and [#5153](https://github.com/lefttosolve2/open-math-agents/pull/5153).
The exact proof path returned 404. The title search returned siblings and an
unrelated conditional prime-extraction PR; it was not a complete exact-file
competitor audit. The latter result does not provide the missing analytic mass
estimate.

Restart only with a reusable verified short-interval theorem at this exponent,
or an explicit substantive plan to formalize its analytic prerequisites. The
prime number theorem or a finite weighted-sum identity alone does not give this
uniform short-interval estimate.

### Blomer–Granville lower bound

ID: `Erdos1081.erdos_1081.variants.blomer_granville.R1.H1`.
Full target SHA256:
`73d5ca345bd8aed50556e5c5d5de453fa5a03395355dd6926c1f7313a936ed88`.

[Exact merged source](https://github.com/lefttosolve2/open-math-agents/blob/e191f84ed55c2358d609a1160837cbc1397e06bd/reductions/Erdos1081.erdos_1081.variants.blomer_granville.R1.lean),
blob `6d0eab2b27c2f075337b28ae04005ce76a4ecac9`:

```lean
def H1 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
  x / Real.log x ^ Erdos1081.alpha / Real.log (Real.log x) ^ C ≤ (Erdos1081.A x : ℝ)
```

The pinned formal-conjectures file defines
`alpha = 1 - 2^(-1/3)`; `A(x)` counts positive integers at most x that are
sums of two positive powerful integers. Its reference is Blomer and Granville,
*Estimates for representation numbers of quadratic forms*, Duke Mathematical
Journal 135 (2006), 261–302. The parent was confirmed merged in
[#18985](https://github.com/lefttosolve2/open-math-agents/pull/18985).
The exact proof path returned 404; the title search returned upper-bound
siblings, not an exhaustive proof-file audit.

Restart with an actual reusable representation-counting lower theorem or its
formal analytic prerequisites. A family of only order sqrt(x) examples would
not meet this target.

## Eligibility and verification limits

Live claim, solved, and AGY status are **inconclusive**. No live desk claim read
was completed during this bounded task. The GitHub PR-search wrapper supplies
no total-count or incomplete-results flags; empty or sibling-only results do
not establish availability. Current proof closure is left null for missing
proof files. No lease should be acquired on this evidence alone.

The parent reports the pinned runtime unavailable. No current proof bytes were
compiled or checked by this reviewer. DISCOVERY.json preserves exact statements,
main-file evidence, source pins, PR observations, unresolved eligibility fields,
and the nine uninspected IDs so the next run need not repeat these exclusions.

