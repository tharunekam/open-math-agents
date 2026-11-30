# A235334: proved statements and exact verification

Let P(n) mean that every positive complementary divisor pair a*b=n has square sum. Write A=2u^2-1 and Q=2u^2+1.

The exact H1 in the pinned reduction is false at u=1, now verified by Lean 4.33.1 with the root-qualified statement guard and only the three allowed axioms. Its intended u>=2 form remains open for unrestricted u. The original parent assumes n>3, which excludes that endpoint; the corrected source is preserved separately in this directory.

## Kernel-verified reduction defect

`A235334H1Counterexample.lean` proves `¬ OMA.R_oeis_a235334_R1.H1` for the exact pinned module. `H1-REFUTATION-VERIFIED.json` records the source digest, actual compiler exit 0, guard, axiom audit, pinned dependencies, run URL and independent scope review. The successful helper ran in a diagnostic job whose later Green14 computation failed; that later failure does not change this completed helper verdict. No catalog disproof submission or parent closure is claimed. Current-main source reconciliation is recorded separately in the verification manifest.

## Further kernel-verified results

- `A235334Normalization.lean` gives the exact quartic parameter with u>=2 from the parent hypotheses. The root-qualified guard, compiler exit 0 and three allowed axioms are recorded in `NORMALIZATION-VERIFIED.json`.
- `A235334CorrectedReduction.lean` checks the corrected H1 domain u>=2, unchanged H2, and the exact conditional reduction to the original parent. The corrected pure source remains `corrected-reduction.lean`; `CORRECTED-REDUCTION-VERIFIED.json` binds the compiled guarded source and its real CI verdict.
- `A235334Squarefree.lean` proves that every positive n satisfying P(n) is squarefree, without any restriction on n or its prime factors. The source and its independent imported type/axiom guard both passed in run46364701608. `SQUAREFREE-VERIFIED.json` records the exact evidence; `A235334-squarefree.md` explains the proof.
- These results establish squarefreeness and the normalization and repair the conditional reduction. General corrected H1, H2 and the parent theorem still need proofs. No canonical reduction edit or disproof submission has been made.

## Ordinary proved results

| File | Exact result |
|---|---|
| A235334-all-prime-powers.md | P(AQ) forces A prime for every u=p^e, with p prime and e>=1. The proof is analytic, without an exponent or prime bound. |
| A235334-mixed-prime-power-bound.md | Any corrected-H1 counterexample at u=k*p^e satisfies u <= (4k)^24, without a coprimality requirement. |
| A235334-twice-prime-power.md | Corrected H1 holds for every u=2*p^e. |
| A235334-three-times-prime-power.md | Corrected H1 holds for every u=3*p^e. |
| A235334-multiples-of-three.md | Every P(n) with n>3 has n=324*v^4-1 and is squarefree; exactly one prime divisor is 3 mod4 and the others are 1 mod8. The quartic step is Cassels's published 1985 Lemma1.1, explicitly cited in the proof. |
| A235334-three-adic-larger-factor.md | For u=3^e*k with 3 not dividing k and T=3^(2e), the prime factors of Q have exactly one of two explicit residue profiles modulo 3T. Composite Q forces k^2 >= 20T-11 for odd u, or >= 26T-14 for even u. |
| A235334-global-three-adic-pattern.md | Every nontrivial candidate has exactly one or three prime divisors 2 mod3, with explicit common-level residues and allocation between A and Q. This is an independently reviewed ordinary theorem; general primality remains open. |
| A235334-inert-part-bound.md | A restricted H2 criterion for u=d*k when the odd primes in d are 3 mod4; it permits arbitrary primes in k and does not assume A prime. |

Each proof has an independent mathematical review preserved here. The results in the table are ordinary mathematical proofs with no Lean or official acceptance claim. The separate H1 refutation above is kernel verified. General corrected H1, H2 and the catalog parent remain unresolved.

## Reproduce the finite parts

The two self-contained standard-library Python programs use exact integer arithmetic and deterministic primality certificates:

```sh
python3 A235334-twice-prime-power-verify.py
python3 A235334-three-times-prime-power-verify.py
```

The first checks 44 exponents after the proven cofactor bound and congruence reduction. The second exhausts 51 bounded coefficient quadratics, 84 even-base exponents, and the five small odd prime powers. Their proof notes explain why these finite sets cover the stated unbounded families.

All source statements are pinned to tharunekam/open-math-agents commit 1802130f1dd8e2b387fb77e9475d80218d2ddf04. Historical shorter filenames in this append-only run directory have the same source bytes; the original filenames above are provided so the stated reproduction commands work directly.
