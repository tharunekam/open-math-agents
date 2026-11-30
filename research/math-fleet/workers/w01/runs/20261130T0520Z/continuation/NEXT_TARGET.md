# Next w01 target: Erdos386.erdos_386.variants.forall.R1.H1

**Status: source-pinned handoff only. No proof authored, target claimed, or remote write performed.**

The concrete next obligation is an unbounded conditional reconstruction step. Given squarefree binomial coefficients whose prime divisors form an interval of prime values, it constructs the required product of consecutive indexed primes. The hard existence assertion H2 remains open.

## Exact source

- Selected repository: `tharunekam/open-math-agents`.
- Main observed at 2026-11-30 06:08:28 UTC: `04ed0fa875d29820eba49c1a95f8ff835764b2af`.
- [Reduction source](https://github.com/tharunekam/open-math-agents/blob/04ed0fa875d29820eba49c1a95f8ff835764b2af/reductions/Erdos386.erdos_386.variants.forall.R1.lean), Git blob `f2d927ee05b287659bb3b02ce45a606f44dba3e2`.
- The full immutable source is preserved at `sources/reductions/Erdos386.erdos_386.variants.forall.R1.lean`.
- Expected import: `OMAReductions.R_Erdos386_erdos_386_variants_forall_R1`.
- Exact solution type: `OMA.R_Erdos386_erdos_386_variants_forall_R1.H1`.
- Exact ID hashes to worker **w01**.

```lean
def H1 : Prop :=
  (∀ k ≥ 2, ∀ N : ℕ, ∃ n ≥ max N (k + 2),
    Squarefree (n.choose k) ∧
    ∃ a b : ℕ, ∀ r : ℕ, r.Prime → (r ∣ n.choose k ↔ a ≤ r ∧ r ≤ b)) →
  ∀ k ≥ 2, ∃ᶠ n in Filter.atTop,
    k ≤ n - 2 ∧ ∃ p q : ℕ, n.choose k = ∏ i ∈ Finset.Ico p q, Nat.nth Nat.Prime i
```

## Concrete argument

Let `π(t) := Nat.count Nat.Prime t`, which counts primes strictly below `t`. For the premise's endpoints `a,b`, choose `p := π(a)` and `q := π(b+1)`.

First show that the prime-factor set of `m := n.choose k` equals
`(Finset.Ico p q).image (Nat.nth Nat.Prime)`. For each prime divisor `r`, choose its index `π(r)`; `Nat.nth_count` recovers `r`. Conversely, each indexed prime in the image lies between `a` and `b`, so the exact support premise makes it divide `m`. The endpoint conversion is:

- `π(a) ≤ i ↔ a ≤ Nat.nth Nat.Prime i`;
- `i < π(b+1) ↔ Nat.nth Nat.Prime i < b+1`.

These are the count/nth order equivalences, with infinitude of primes. They handle arbitrary endpoints, including an empty interval; no artificial `a ≤ b` or `p < q` premise is required.

The bound `n ≥ k+2` makes `n.choose k` positive. Squarefreeness gives equality with the product of its prime factors. Injectivity of the nth-prime enumeration converts the image product to the required indexed product. Finally fix `k ≥ 2`, request a premise witness at every threshold `N=B+1`, and use the resulting unbounded set to obtain `Frequently atTop`.

## Existing pattern and first implementation action

The sibling source [`proofs/Erdos386.erdos_386.R1.H1.lean`](https://github.com/tharunekam/open-math-agents/blob/04ed0fa875d29820eba49c1a95f8ff835764b2af/proofs/Erdos386.erdos_386.R1.H1.lean), blob `3815f101ea32b6a2f549b962ede403bba77dc93c`, is preserved in `sources/proofs/`. It already supplies the product-reconstruction and unboundedness pattern using `Nat.prod_primeFactors_of_squarefree`, `Finset.prod_image`, `Nat.nth_injective`, `Nat.frequently_atTop_iff_infinite`, and `Set.infinite_of_not_bddAbove`. Its hypothesis already gives an indexed prime-factor set; the interval-to-index conversion is the new work here. Do not use the sibling as if it already proved this forall variant.

**First action after a refreshed admission check and exact lease:** implement and compile only the prime-factor-set identity for an arbitrary nonzero natural `m` with the given prime-divisor support. Resolve the count/nth endpoint and prime-factor membership APIs there, then assemble the exact H1 with the existing product/unboundedness pattern.

The [official current Nat.Nth documentation](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Nth.html) confirms the prospective lemma names and orientations. This is API research, not a claim that the frozen Mathlib compiler has accepted them. Mathematical feasibility is high; the remaining implementation obstacle is a modest finite-set extensionality proof and pinned API elaboration.

## Admission snapshot

CONTROL revision **298**, updated **2026-11-30T06:06:53Z**, Git blob `b954d77a23ec992963891e8badd3c26c7085f782`, contains no record or lease for this target or any `Erdos386` target. Other active targets belong to w01, w04 and w05 and do not overlap.

The complete local tree at `127ba4d24a4e46b35eb664a7ee10a3d6579cf554`, combined with the complete seven-commit comparison to the main pin above, shows no proof of this H1, no proof of the forall parent, no H1 descendant reduction, and no alternate reduction closing the forall parent. Existing root/two-variant sibling steps do not close this exact target.

All five currently open PRs across all bases—**#3, #16, #17, #20, #22**—had every changed filename inspected. None overlaps the target or its ancestors/descendants. `NEXT_TARGET.json` preserves the compared paths, PR heads/files, exact statement and control snapshot details.

This snapshot is **not** a lease. Refresh main, CONTROL, closure and open PRs immediately before the next run takes the target. No claim of H2 or parent-conjecture closure is authorized by this handoff.
