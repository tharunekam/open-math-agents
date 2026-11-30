# Independent review: BHP quantitative bound to the central Mangoldt interval

## Verdict and scope

**PASS for the ordinary mathematical transfer, conditional on the exact quantitative prime-counting theorem stated in the source note.** I found no endpoint, ceiling, natural-division, logarithm-weight, constant, or eventual-quantifier defect.

This review binds to the source note at owner-repository commit `e17b5373d5b294fea8ef72bf52888989104b31d7`, not a mutable branch. It is an independent review of w01's research artifact. It is not a new proof development, Lean verification, official checker verdict, eligibility certification, catalog closure, or external submission. The root agent is checking the primary paper independently; that source inspection is not asserted as work performed by this reviewer.

Reviewed target:

`CramerConjecture.cramer_conjecture.variants.baker_harman_pintz.R1.H1.R1.H1`.

## Exact source identities

| Artifact | Git blob | SHA256 |
| --- | --- | --- |
| `BHP_SOURCE_TRANSFER.md` | `e97d3fc76ca2a8a0efb62165a644173d5a5ad402` | `6b0c9e0cc5048f441a9d7e52aa08ed608444a703d352a7c2f6b66b4735cd780a` |
| `EVIDENCE.json` | `aa2a417f6465b4617e64018a74f5f2a8cb633a95` | `61f98bde608d74af9d294ca5630b0ceeb9b1ae4ce003f16fc5bbaa6666578fb1` |
| Exact target reduction | `945460178d1ff7392be9766048fe906f6a5c1b8c` | `0ec9db82e8c1c6e4fe19f18b0e3f913a915c0815d9296e7386a09ae8e12739af` |

All three local source copies were checked against their Git blob identities. Their paths are under `source/` in this review directory. The reduction was read directly from the same owner-repository commit. It agrees with the statement blob claimed by w01.

The exact definition is:

```lean
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ a : ℕ in atTop,
    let h := ⌈2 * (a : ℝ)^(0.525 : ℝ)⌉₊
    c * h ≤ ∑ k ∈ Ico (a+h-h/2) (a+h+h/2), (Λ k : ℝ)
```

The source note uses the same interval, factor 2 inside the ceiling, natural floor division, exponent, non-strict conclusion, and eventual natural quantifier. No statement weakening was found.

## Independent derivation

Let θ = 21/40 = 0.525, a be a sufficiently large natural number, A = a^θ, h = ceil(2A), d = floor(h/2), L = a+h-d, U = a+h+d, and x = L-1. In real inequalities below, natural numbers are cast to the reals.

### Elementary cutoff and small inputs

The note's required elementary conditions are A ≥ 2 and 3A ≤ a/2. Their eventual validity follows from θ < 1. A stronger explicit check is available: both hold for every natural a ≥ 64.

For a > 0, A^40 = a^21. Hence A ≥ 2 follows from a^21 ≥ 2^40, while 6A ≤ a follows from 6^40 ≤ a^19. At a = 64 the two integer comparisons hold, and both remain true for larger a. I independently checked these integer inequalities without floating-point arithmetic. For example:

- 64^19 = 20769187434139310514121985316880384.
- 6^40 = 13367494538843734067838845976576.

If the prime-counting theorem holds for all x ≥ X0, choose a natural N ≥ max(64, ceil X0). Then every a ≥ N satisfies the elementary conditions and x ≥ a ≥ X0. Thus there is no need to prove the target for the exceptional small naturals. The target explicitly permits a finite exceptional prefix.

This cutoff does not supply an explicit BHP threshold. It only makes the elementary transfer threshold explicit.

### Ceiling, division, and natural subtraction

Because A ≥ 2, the nonnegative natural ceiling has its usual inequalities:

2A ≤ h < 2A+1 ≤ 3A.

In particular h ≥ 4 and d ≤ h. Therefore a+h-d is not truncated by natural subtraction, L ≥ 1, and x = L-1 agrees with ordinary integer subtraction.

The parity calculation is exact:

| h | d | L | U | x | U-L |
| --- | --- | --- | --- | --- | --- |
| 2m | m | a+m | a+3m | a+m-1 | h |
| 2m+1 | m | a+m+1 | a+3m+1 | a+m | h-1 |

Thus x ≥ a, U-L = 2d ≥ h-1, and no unaccounted parity term occurs.

### The BHP interval fits strictly below the upper endpoint

Using h ≤ 3A ≤ a/2,

a ≤ x ≤ a+h ≤ 3a/2.

Since θ is positive and at most 1,

x^θ ≤ (3a/2)^θ = (3/2)^θ A ≤ (3/2)A.

Meanwhile,

U-L = 2d ≥ h-1 ≥ 2A-1 ≥ (3/2)A,

where the last inequality is exactly A ≥ 2. Consequently x^θ ≤ U-L, and therefore

x+x^θ ≤ (L-1)+(U-L) = U-1.

This is stronger than merely placing the upper real endpoint below or at U. It correctly excludes the natural number U.

### Exact prime-count endpoints

Use the conventional π(t) = number of primes p ≤ t, for real t. Let P be the finite set of primes counted by π(x+x^θ)-π(x). Every p in P satisfies x < p ≤ x+x^θ.

Because x = L-1 is an integer:

- p > x implies p ≥ L.
- p ≤ x+x^θ ≤ U-1 implies p < U.

Hence P is a subset of the exact natural interval Ico L U. A prime equal to L is retained; a prime equal to U is excluded. The proof works if the quoted source theorem is stated for all sufficiently large integers x instead of all sufficiently large reals, because the chosen x is an integer.

The real prime-counting convention must be made explicit in formalization. With the standard convention, the prime set cardinality is exactly the displayed difference, not an approximation.

### Mangoldt weights and the constant

For large a, x > 1, so log x > 0. Every p in P is prime and satisfies p > x; hence Λ(p) = log p ≥ log x. Also Λ(k) ≥ 0 for every natural k. Restricting the full sum to P therefore gives

sum over k in Ico L U of Λ(k)
≥ sum over p in P of log p
≥ |P| log x.

Assume the exact quantitative input

π(x+x^θ)-π(x) > (9/100) x^θ / log x.

Multiplication by the positive log x gives

|P| log x > (9/100) x^θ
≥ (9/100) A
≥ (3/100) h.

The final inequality is h ≤ 3A. Weakening the strict inequality yields the target with c = 3/100 > 0. No contribution from prime powers needs to be subtracted: their nonnegative weights can only increase this lower bound.

## Reference theorem strength

The quantitative prime-count lower bound is sufficient, with exactly the exponent 21/40. Its quantification must apply to every sufficiently large input x, not merely a sequence of x. Its constant must be a fixed positive number; the note's 9/100 yields the stated 3/100 without adjustment.

The prime-existence assertion alone is insufficient for this proof. One guaranteed prime gives a Mangoldt contribution on the scale of log a, whereas h is on the scale of a^θ and log(a)/a^θ tends to zero. The note correctly distinguishes these statements.

This reviewer did not independently render the publisher PDF. The final source-correspondence claim should incorporate the root agent's primary-source check of the quantitative final inequality. Conditional on that check, no additional analytic premise is used by the transfer itself.

## Remaining formal and operational gates

- The quantitative BHP input must be available as a legitimate checked theorem, or its analytic proof must be formalized. It cannot be introduced as a new axiom or imported through an unresolved sorry.
- A Lean implementation must bind the exact original H1 from the root namespace, implement the prime-count/cardinality correspondence, preserve the natural endpoint arithmetic, and obtain the allowed-axiom report for the resulting theorem.
- This review does not certify live claims, prior-art eligibility, reduction closure, or the absence of competing work.
- Unchanged sibling tent and prime-power results were not rechecked or recounted.
- No Lean, Lake, official checker, remote workflow, service, or mathematical executable from the repository was run in this review.

## Handoff

The actionable outcome is an independently reviewed ordinary transfer with explicit endpoint and small-input accounting. The remaining substantive obstacle is the checked quantitative analytic input, not a defect in the elementary interval conversion.

Do not dispatch this research note as a complete Lean proof. Combine this review with the primary-source verification, preserve its exact hashes, and carry the missing analytic premise explicitly in the owner checkpoint.
