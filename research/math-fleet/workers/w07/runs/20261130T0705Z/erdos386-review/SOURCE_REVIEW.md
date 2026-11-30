# Independent exact-source review: Erdős 386 forall R1.H1

**Verdict: pass. No mathematical or source-correctness repair is required for the reviewed bytes.** The result is the registered conditional H1 bridge. It does not prove the existence premise H2 or the parent conjecture.

The proof has 50 lines and 2,438 bytes: SHA256 `d7f0fb23af15cf3c80dc03de661054856a62d6e9caeac1b96514f9e1b8f894b2`, Git blob `3af10fba1e5bc582b3bc421d902358224bb099f2`, at [research source `6241d16736a11fba205175f4c8fc59e253c7c576`](https://github.com/tharunekam/open-math-agents/blob/6241d16736a11fba205175f4c8fc59e253c7c576/proofs/Erdos386.erdos_386.variants.forall.R1.H1.lean). The exact reduction was independently fetched at current main `8f25765fb90e6a449159638d3082a1cd62b03583` and frozen checker `e191f84ed55c2358d609a1160837cbc1397e06bd`; both match blob `f2d927ee05b287659bb3b02ce45a606f44dba3e2` and SHA256 `4053f1b06af04b74d184c8c605ef30bb745ee2aa619f00b6e0b90a45adfd1d2a`.

## Exact quantifiers and construction

The candidate imports only `OMAReductions.R_Erdos386_erdos_386_variants_forall_R1` and declares exactly `OMA.solution : OMA.R_Erdos386_erdos_386_variants_forall_R1.H1`.

Its opening `intro h k hk` keeps an arbitrary prescribed `k ≥ 2` fixed. The premise supplies, at every threshold `N`, an `n ≥ max N (k+2)` such that `n.choose k` is squarefree and its prime divisors are precisely the primes in some numeric interval `[a,b]`. The desired conclusion is frequent existence at `atTop` for this same `k`. The proof does not replace the universal quantifier over `k` by an existential one.

After converting the frequent-existence statement to infinitude of the natural solution set, the candidate assumes an upper bound `B`. It invokes the premise at `N = B+1`, obtaining both `B+1 ≤ n` and `k+2 ≤ n` by the two projections from the maximum. Thus the witness exceeds the proposed upper bound. The bounds also give `k ≤ n-2` for the conclusion and `k ≤ n` for `Nat.choose_pos`, establishing the explicitly used fact `n.choose k ≠ 0`.

The endpoints and the witness may vary with `B` and `n`. This is permitted: `p,q` are existentially quantified within the predicate on each solution `n`.

## Both directions of the prime-factor identity

Write `m = n.choose k`, let `π(t)` count primes strictly below `t`, and let `P(i)` enumerate primes from index zero. The actual code sets

`p = π(a)` and `q = π(b+1)`.

It proves `m.primeFactors = (Finset.Ico p q).image P` by finite-set extensionality.

**Forward direction.** Membership in `m.primeFactors` supplies primality of `r`, divisibility `r ∣ m`, and nonzeroness of `m`. The exact interval-support premise then supplies `a ≤ r` and `r ≤ b`. The image witness is `i = π(r)`. Since `r` is prime, `P(π(r)) = r`. The lower endpoint becomes `π(a) ≤ π(r)` through the count/nth order equivalence. The upper endpoint becomes `π(r) < π(b+1)` through the strict equivalence and `r < b+1`. This establishes membership in the half-open index interval and the correct image equality.

**Reverse direction.** An image element is `P(i)` for `p ≤ i < q`. Infinitude of primes proves `P(i)` is prime. The same two order equivalences give `a ≤ P(i)` and `P(i) < b+1`; natural arithmetic gives `P(i) ≤ b`. The interval-support premise supplies divisibility. The candidate explicitly supplies the previously proved `m ≠ 0` when reconstructing membership in `m.primeFactors`.

The strict upper index count is at **`b+1`**, so the numeric upper endpoint remains inclusive. Neither `a` nor `b` is assumed prime. The proof introduces no `a ≤ b` or `p < q` premise. Empty prime intervals, intervals containing no prime, and reversed endpoints therefore require no omitted branch. The empty-product case is supported by squarefree reconstruction; under the full binomial assumptions an empty support may be impossible, but the implication does not need an additional nonempty-interval hypothesis.

## Product and infinitude

Squarefreeness reconstructs `m` as the product of its distinct prime factors. Rewriting by the proved finite-set equality changes that product to one over the image of the index interval. `Finset.prod_image` applies because nth-prime enumeration is injective. Thus no repeated factor is silently discarded and no prime exponent is inserted.

The resulting `n` belongs to the exact solution set for the fixed `k`. Its assumed upper bound gives `n ≤ B`, whereas the original threshold gave `B+1 ≤ n`; `omega` closes this contradiction. Hence the set is unbounded, then infinite, and therefore frequent at `atTop`. The candidate proves infinitely many solutions conditional on H2; it makes no eventual-for-all-`n` claim.

The reconstruction and unboundedness calls match the credited [existing sibling proof](https://github.com/tharunekam/open-math-agents/blob/8f25765fb90e6a449159638d3082a1cd62b03583/proofs/Erdos386.erdos_386.R1.H1.lean), blob `3815f101ea32b6a2f549b962ede403bba77dc93c`. The sibling already assumes the indexed prime-factor image; the new candidate proves that missing conversion and preserves the stronger prescribed-`k` quantifier. It does not invoke the sibling theorem as if that theorem already solved this target.

## Pinned API evidence and source dependencies

This review directly inspected the relevant Mathlib declarations at the actual pinned revision `0df444a360eaa60ab8c11dca51a86af692955474`, rather than relying on current documentation alone:

| Source | Declarations checked | Finding |
|---|---|---|
| [Nat.Nth](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Nat/Nth.lean) | `count_le_iff_le_nth`, `lt_nth_iff_count_lt`, `nth_count`, `nth_mem_of_infinite`, `nth_injective` | Exact hypotheses and directions used in the proof agree. |
| [Nat.PrimeFin](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Nat/PrimeFin.lean) | `mem_primeFactors` | The required primality, divisibility, and nonzero conjunction matches both uses. |
| [Nat.Choose.Basic](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Nat/Choose/Basic.lean) | `choose_pos` | The required `k ≤ n` follows from the extracted `k+2 ≤ n`. |

`PINNED_API_REVIEW.json` and `FETCH_MANIFEST.json` preserve these immutable references and content identities. The executable proof contains no `sorry`, `admit`, new axiom, unsafe command, native-computation bypass, custom elaborator, or reference to the parent conjecture, H2, or reduction `main`. Ordinary `omega`, `rw`, and the restricted `simpa only` use standard proof-producing facilities.

The research commit does not contain the reduction at the top-level reduction path. This is not a change of theorem: the exact checker checkout supplies the independently verified frozen reduction, and the separate runtime audit checks that binding. The handoff itself was published later at `d6ef13e3efcbc8785207f355f0d6be6e46fc13ca`; its pending-verification wording is a dated observation.

## Separate runtime evidence

The separate independent artifact review for [run `46369437107`](https://github.com/tharunekam/open-math-agents/actions/runs/46369437107) has SHA256 `6e9ddf7c4a5a500b6c10f617ca97cd401dc71a7e6eb98d07710c87692a729672` and passes 145 checks. Its exact source hash matches this review. It records zero checker/build/proof exits, the root-qualified H1 guard, compiled source-plus-guard SHA256 `22c71706b7db24cbeea72760a10c1a89c3ba29b71d7c153ac341e45c4525dfbd`, and actual axioms `[propext, Classical.choice, Quot.sound]`.

That runtime audit is a separate verification result. This reviewer did not repeat compilation or the artifact audit. No acceptance of a later clean PR head or completed merge is inferred from the hosted research run.

## Current admission and coordination limits

At the final admission observation on 2026-11-30 at 07:07:31 UTC, main remained `8f25765fb90e6a449159638d3082a1cd62b03583`. A complete 62,814-entry baseline tree and the complete ten-commit comparison show no exact proof, forall-parent proof, exact-H1 descendant reduction, or alternate forall reduction that closes this target. All five open PRs across all bases—#27, #26, #17, #16, and #3—had their changed-file lists inspected. The two generic helper-request files were also read; their actual queued declarations do not overlap Erdos386.

CONTROL revision 357 at commit `9fd20eba3a2a0a5fdd4a3a065f9d984a60b65745` retains the exact target as w01 research work with no target lease or publish intent. Another controller holds w01 generation 9. This is existing work to review, not a free worker or a new target assignment for this reviewer. `ADMISSION.json` preserves the snapshot, which must be refreshed before any future mutation. This review confers no lease or publication authority.

All project reads were confined to the selected repository. The only other repository reads were the explicitly permitted pinned public Mathlib dependency. No branch write, claim, PR, merge, comment, or coordinator mutation was performed.
