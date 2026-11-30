# Independent review: boundary carries and finite-prime CRT

**Verdict: the ordinary mathematical arguments pass. One statement about prior Lean verification needs narrowing.** The universal boundary-carry identity and the finite-prime progression construction are correct under their stated hypotheses. Neither has been compiled in this review, and neither supplies the simultaneous all-prime witness required by the catalog target.

The reviewed [original note](REVIEW.original.md) is exactly the new-file patch at commit `22fbf6cc7ca84c55611d67d75489ba2bc5c9b8dd`, path `research/math-fleet/workers/w06/runs/20261130T022606Z/REVIEW.md`. Its 10,182 bytes have SHA256 `5d96309467b7f9edb9aaf0ecbf0b3ca242922596fca164ff7697bec693807bb1` and Git blob `05c797d2819aa73c74292a04a0e5ae62affb8f77`. The source binding was checked independently against the immutable commit.

## 1. Universal identity

Let `p` be prime, `e,q,j` natural numbers, `P=pᵉ`, `j<P`, `n=Pq+j`, and `c=⌊2j/P⌋`. Write `νₚ(t)` for the valuation of a positive integer and `Vₚ(x)=νₚ(binomial(2x,x))`. Then

\[
V_p(n)=V_p(j)+V_p(q)+c\,\nu_p(2q+1).
\]

Kummer counts the positive indices `a` for which `pᵃ ≤ 2(x mod pᵃ)`. At indices `1≤a≤e`, `n` and `j` have the same residue. All carries of `j` lie here: for `a≥e+1`, `pᵃ≥pP≥2P>2j`.

For a higher index `a=e+b`, set `B=pᵇ` and `u=q mod B`. Euclidean division gives `n mod(PB)=Pu+j`. Write `2j=cP+s` with `0≤s<P`; since `j<P`, `c∈{0,1}`. The high carry condition is therefore

\[
B\le2u+c
\iff (B\le2u)\ \lor\ (c=1\land B=2u+1),
\]

and the alternatives are disjoint. The first counts ordinary carries of `q`. For the second, `1≤2u+1<2B` and `2q+1≡2u+1 (mod B)`, so `B=2u+1` is equivalent to `B∣2q+1`. Counting positive such `b` gives precisely `νₚ(2q+1)`.

| Boundary case | Check |
|---|---|
| `p=2` | Every `B` is even, so `B=2u+1` is impossible; `ν₂(2q+1)=0`, even when an incoming carry is present. |
| `e=0` | `P=1`, `j=0`, and `c=0`; the low range is empty and both sides equal `Vₚ(q)`. |
| `q=0` | The correction is `νₚ(1)=0`; `n=j`. |
| `c=1` | The correction counts every propagated boundary carry, with no bound on its length. |

The odd-prime example is valid: if `q=(pᵗ−1)/2`, `j=(p+1)/2`, and `t≥1`, the base-`p` digits of `q` are all `(p−1)/2`, so `Vₚ(q)=0`, while `Vₚ(j)=1` and `νₚ(2q+1)=t`.

## 2. Finite cutoffs and the verification correction

The proposed cutoff `b=2(n+q+j)+2` works. It is strictly above `logₚ(2q)`, while `e+b` is strictly above `logₚ(2n)` and `logₚ(2j)`. Also `2q+1<pᵇ`. Thus the stated Mathlib APIs apply with their actual exclusive upper bounds. Splitting `Ico 1 (e+b)` into `Icc 1 e` and the translate of `Ico 1 b` is correct, including `e=0`. A formal proof must establish a disjoint finite-set decomposition and cardinal equality, not merely membership implications.

The [existing verification record](../../../proof-work/review-w06-20261129/VERIFICATION.json) and [CarryCompression source](../../../proof-work/review-w06-20261129/CarryCompression.lean) were read without recompilation. They certify `high_block_mod` and the **pointwise** no-incoming-carry equivalence `high_block_carry_iff`. They explicitly leave the full valuation/cardinality equality unformalized. Accordingly, the new note's phrase “checked no-incoming-carry identity” should mean that local carry equivalence, not an already kernel-checked equality `Vₚ(Pq+j)=Vₚ(j)+Vₚ(q)`. This is a verification-scope correction, not a failure of the mathematics.

The pinned Mathlib source was inspected at commit `0df444a360eaa60ab8c11dca51a86af692955474`: [Kummer's finite count](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Nat/Choose/Factorization.lean), declaration `Nat.factorization_choose'`, and [valuation by divisibility counts](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Nat/Factorization/Basic.lean), declaration `Nat.factorization_eq_card_pow_dvd_of_lt`. Their Git blobs match those recorded by the author.

## 3. Finite-prime construction and progression invariance

For `L≥19`, each selected prime `p>L` is odd. The independently retrieved [R4 reduction](https://api.github.com/repos/lefttosolve2/open-math-agents/git/blobs/dc5d6dd8b3463f8d5600dea352d6ee35bd440c63) uses

\[
M=\frac{L!}{2^{s-1}}\prod_{L/2<\ell\le L,\ \ell\text{ prime}}\ell.
\]

Its valuation-budget hypothesis makes the quotient positive and exact. Hence `M>0`, and every prime dividing `M` is at most `L`.

For an avoidance prescription, `n≡−1 (mod p)` gives `n−i≡−(i+1)`, nonzero modulo `p` for every `0≤i<L`.

For an appearance prescription, fix `0≤j<L` and `e≥1`. Put `P=pᵉ`, `δ=1` when `2j≥p` and `δ=0` otherwise, and `r=e−δ`.

- If `2j≥P`, then `e=1` because `j<p` and `p²>2j`. There is already one low carry. Taking `q≡1 (mod p)` makes `q` a unit and guarantees payment of the required exponent one.
- Otherwise the incoming carry is zero, `Vₚ(j)=δ`, and `Vₚ(n)=δ+Vₚ(q)`. For `r>0`, prescribe `q≡(pʳ+1)/2 (mod pʳ)`. At every `1≤b≤r`, its residue is `(pᵇ+1)/2`, so there are at least `r` carries. This residue is a unit modulo `p`. The `r=0` choice `q≡1 (mod p)` also has the required unit property.

In each case prescribe `n≡j+Pq₀ (mod p^(e+max(1,r)))`. For every such natural `n≥L`, the quotient `q=(n−j)/P` is well-defined and retains the chosen residue. Consequently `νₚ(n−j)=e` exactly. No other window term is divisible by `p`, since two different offsets have nonzero difference of absolute value less than `p`. Thus

\[
\nu_p\!\left(\prod_{i=0}^{L-1}(n-i)\right)=e,
\qquad V_p(n)\ge e.
\]

The equality concerns the **window valuation**. The central-binomial valuation need not equal `e` and may change along the progression; its lower bound persists because the required low residues persist.

The finitely many prime-power moduli are pairwise coprime and coprime to `M`. CRT therefore yields a residue class modulo their positive product with `M`. Every member above `L`, not just a selected representative, has all prescribed exact valuations, payments, and avoidance conditions. Adding a period changes each relevant quotient by a multiple of its prescribed quotient modulus. Mathlib's [finite-list CRT](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Nat/ChineseRemainder.lean) supplies a suitable existence API.

## 4. Limits and concrete next gate

R4.H2 requires **one endpoint** paying every prime greater than `L` that divides its window. Finite prescribed-prime feasibility does not ensure this: unprescribed prime factors remain uncontrolled. The author's Dirichlet observation about the alignment-only class is correct. For positive `M`, that class contains arbitrarily large primes `n`; for `n>2`, doubling `n` in base `n` has no carry, so `Vₙ(n)=0`. This observation concerns the alignment-only class and is not a claim about prime endpoints in every augmented CRT class. The needed Dirichlet theorem is present in the inspected [pinned Mathlib source](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/LSeries/PrimesInAP.lean).

The next formalization gate is a complete universal identity with only `p.Prime` and `j<pᵉ`, retaining `p=2`, `e=0`, and arbitrary incoming carry. The reviewed Kummer route needs the finite-set split, injective high-index translation, disjoint exceptional set, and exact cardinal count; an equivalent factorial-valuation proof may establish the same statement. A separate CRT theorem should quantify finite prime prescriptions and prove the conclusions for every sufficiently large member of the resulting progression. Each requires frozen source, guarded kernel compilation, axiom audit, and independent statement review before being called Lean verified. Any catalog work additionally requires current eligibility and a complete exact target proof; these research lemmas do not establish R4.H2.

No old endpoint scan, finite test suite, or previously completed Lean check was rerun. This review performed no new Lean development, claim, PR, submission, or remote mutation. It does not refresh catalog eligibility or mathematical novelty status.
