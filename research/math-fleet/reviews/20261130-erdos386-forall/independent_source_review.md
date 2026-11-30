# Independent review of Erdős 386, forall variant R1.H1

**Verdict.** The exact conditional H1 proof passes mathematical and source review. No changes are required. This review was performed by an independent Codex review agent. Kernel acceptance and the hosted artifact are assessed separately.

## Target and quantifiers

The parent defines H1 as an implication whose antecedent is the unfolded H2. Its consequent fixes each natural k ≥ 2 before asserting frequent suitable values of n. Lines 6–11 introduce the global antecedent h and an arbitrary k, hk. The witness comes from h k hk (B + 1), so the index k is unchanged for every bound B. The endpoints may depend on the witness. The sibling with existential k supplies a proof pattern only.

## Bounds and positivity

Lines 11–14 project B + 1 ≤ n and k + 2 ≤ n from the same maximum bound. The latter implies k ≤ n, so Nat.choose_pos makes m = n.choose k nonzero. It also yields k ≤ n - 2 with natural subtraction in line 46. Natural addition at B + 1 and b + 1 is unbounded.

## Prime-factor inclusion

For π(t) = Nat.count Nat.Prime t, primes strictly below t are counted, and P(i) = Nat.nth Nat.Prime i enumerates all primes starting at index zero. Lines 19–33 take a prime factor r, extract primality and r ∣ m, then apply the antecedent to obtain a ≤ r ≤ b. Choosing i = π(r) gives P(i) = r by Nat.nth_count. The two count/nth equivalences turn a ≤ r and r < b + 1 into π(a) ≤ i < π(b + 1). This supplies the required image witness.

## Reverse inclusion and endpoints

Lines 34–43 take i in Ico (π(a)) (π(b + 1)). The i-th prime is prime by infinitude. The same count/nth equivalences give a ≤ P(i) and P(i) < b + 1, hence P(i) ≤ b. The reverse implication in hab gives divisibility and hm supplies nonzeroness for membership in primeFactors. This includes a prime upper endpoint, handles composite endpoints, and works when the interval has no primes. If a > b, π(a) ≥ π(b + 1), so the index interval and the image are empty. Neither direction assumes p < q. For a = b prime, the count jumps exactly once.

## Product and frequency

Lines 44–48 use squarefreeness to reconstruct m as the product of its distinct prime factors. Finset.prod_image then uses injectivity of P on all indices, valid by infinitude of primes, so no factor is lost. Empty products agree at 1 if that case is reached. Lines 8–10 and 49–50 assume an upper bound B on the solution set, then apply it to the constructed n. This contradicts B + 1 ≤ n. Unboundedness implies infinitude, and Nat.frequently_atTop_iff_infinite gives the required frequency for the fixed k.

## Dependencies and scope

The only direct import is the exact reduction module. The submitted file declares only OMA.solution. It uses H2 solely through the implication's local argument h. Neither the sibling proof, the parent reduction theorem main, nor the upstream conjecture occurs as a proof term. There is no explicit axiom, sorry, admit, unsafe declaration, guard override, or additional assumption in the submission. Transitive axiom dependencies are a matter for the checker audit. The argument proves conditional H1 only. The existence assertion H2 and the unconditional forall variant remain unresolved by this submission.

## Verifier adaptation

A normalized full-byte comparison against the co-located Erdős 324 driver and workflow at the proof commit produced empty diffs. Substitutions covered target identifiers, target-specific labels and paths, and the parent blob. Source checkouts use commit pins and the workflow grants contents: read. The official check.sh is byte-identical at the recorded main and checker commits. It generates the root-qualified guard and checks the printed axioms against propext, Classical.choice and Quot.sound. This describes the verifier source. Actual guard, actual axiom report, and acceptance require the separate hosted evidence.

## Reviewed inputs

Git blob IDs and SHA-256 digests were recomputed from the retrieved UTF-8 bytes. The selected main and frozen checker copies of the parent match.

| Source | Git blob | SHA-256 |
|---|---|---|
| [proof](https://github.com/tharunekam/open-math-agents/blob/6241d16736a11fba205175f4c8fc59e253c7c576/proofs/Erdos386.erdos_386.variants.forall.R1.H1.lean) | `3af10fba1e5bc582b3bc421d902358224bb099f2` | `d7f0fb23af15cf3c80dc03de661054856a62d6e9caeac1b96514f9e1b8f894b2` |
| [reduction](https://github.com/tharunekam/open-math-agents/blob/5f6ad4f06bff89441b747a758069a716ffaac40e/reductions/Erdos386.erdos_386.variants.forall.R1.lean) | `f2d927ee05b287659bb3b02ce45a606f44dba3e2` | `4053f1b06af04b74d184c8c605ef30bb745ee2aa619f00b6e0b90a45adfd1d2a` |
| [handoff](https://github.com/tharunekam/open-math-agents/blob/d6ef13e3efcbc8785207f355f0d6be6e46fc13ca/research/math-fleet/workers/w01/runs/20261130T0645Z/REVIEW_HANDOFF.md) | `928298d94bb9fa48c4ce68fa53fb7b9bd17e9a91` | `39c1f2b76a2b4a76c37aff4d59e53a1a67cc0ee2ea3952bfd974ed746f4e9d63` |
| [sibling](https://github.com/tharunekam/open-math-agents/blob/5f6ad4f06bff89441b747a758069a716ffaac40e/proofs/Erdos386.erdos_386.R1.H1.lean) | `3815f101ea32b6a2f549b962ede403bba77dc93c` | `13f883be6f077fc16911e45160596500993c6a432b3ed64d9ce95979ad88048a` |
| [checker](https://github.com/tharunekam/open-math-agents/blob/5f6ad4f06bff89441b747a758069a716ffaac40e/tools/check.sh) | `0863c4994bab16c572c45e96c10ce850144e9a47` | `566f63c7c34f4541181ffa8a3a7bd2705dd59641b08555f93875abc3300124a6` |
| [driver](https://github.com/tharunekam/open-math-agents/blob/6241d16736a11fba205175f4c8fc59e253c7c576/research/math-fleet/workers/w01/verify_erdos386_forall.py) | `4f12e37dbc5a83b1a4793abaa25b438b68435dd1` | `77fccaab0360f17a31f19daee1d33bbd5c98b7e20fc6c04283c837aac7d81565` |
| [workflow](https://github.com/tharunekam/open-math-agents/blob/6241d16736a11fba205175f4c8fc59e253c7c576/.github/workflows/math-fleet-w01-erdos386-forall-verify.yml) | `b821a97b4120a08134e366aa9fc22f6b422bb931` | `6015f689f6d76195021c237646d4bd6b3d4edda3cb34e55fe3f226af32e7d645` |
| [templateDriver](https://github.com/tharunekam/open-math-agents/blob/6241d16736a11fba205175f4c8fc59e253c7c576/research/math-fleet/workers/w01/verify_erdos324.py) | `c0526cf532b615baf5343d02c1c26dd263a6a2bc` | `348f4ce107d58f09692839fa507b932d6f5c96c06504e3ecc73e349646b7f3dd` |
| [templateWorkflow](https://github.com/tharunekam/open-math-agents/blob/6241d16736a11fba205175f4c8fc59e253c7c576/.github/workflows/math-fleet-w01-erdos324-verify.yml) | `5c5a0bf71599ad8b0c17c3498024a571f7a98a47` | `110c9a84accc3cefda48f87687e4019af6d782f08773e71d0574d8484af1dc60` |
