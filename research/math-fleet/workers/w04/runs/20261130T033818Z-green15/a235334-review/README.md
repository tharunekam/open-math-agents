# A235334: proved statements and exact verification

Let P(n) mean that every positive complementary divisor pair a*b=n has square sum. Write A=2u^2-1 and Q=2u^2+1.

The registered H1 is false at u=1. Its intended u>=2 form remains open for unrestricted u. The original parent assumes n>3, which excludes that endpoint; the corrected source is preserved separately in this directory.

## Proved results

| File | Exact result |
|---|---|
| A235334-all-prime-powers.md | P(AQ) forces A prime for every u=p^e, with p prime and e>=1. The proof is analytic, without an exponent or prime bound. |
| A235334-mixed-prime-power-bound.md | Any corrected-H1 counterexample at u=k*p^e satisfies u <= (4k)^24, without a coprimality requirement. |
| A235334-twice-prime-power.md | Corrected H1 holds for every u=2*p^e. |
| A235334-three-times-prime-power.md | Corrected H1 holds for every u=3*p^e. |
| A235334-multiples-of-three.md | Every P(n) with n>3 has n=324*v^4-1 and is squarefree; exactly one prime divisor is 3 mod4 and the others are 1 mod8. The quartic step is Cassels's published 1985 Lemma1.1, explicitly cited in the proof. |
| A235334-inert-part-bound.md | A restricted H2 criterion for u=d*k when the odd primes in d are 3 mod4; it permits arbitrary primes in k and does not assume A prime. |

Each proof has an independent mathematical review preserved here. These are ordinary mathematical proofs; no Lean-kernel or official acceptance is asserted. General corrected H1, H2 and the catalog parent remain unresolved.

## Reproduce the finite parts

The two self-contained standard-library Python programs use exact integer arithmetic and deterministic primality certificates:

```sh
python3 A235334-twice-prime-power-verify.py
python3 A235334-three-times-prime-power-verify.py
```

The first checks 44 exponents after the proven cofactor bound and congruence reduction. The second exhausts 51 bounded coefficient quadratics, 84 even-base exponents, and the five small odd prime powers. Their proof notes explain why these finite sets cover the stated unbounded families.

All source statements are pinned to tharunekam/open-math-agents commit 1802130f1dd8e2b387fb77e9475d80218d2ddf04. Historical shorter filenames in this append-only run directory have the same source bytes; the original filenames above are provided so the stated reproduction commands work directly.
