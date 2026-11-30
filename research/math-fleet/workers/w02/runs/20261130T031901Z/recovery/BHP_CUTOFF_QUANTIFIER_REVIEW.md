# Narrow independent review: BHP cutoff and eventual quantifiers

**Verdict: PASS, with the source threshold convention made explicit.** No error was found in the claimed elementary cutoff `a >= 64` or the passage to an eventual statement on natural numbers.

Reviewed file: `math_w02_bhp_review/REVIEW.md`.

Reviewed SHA256: `091bd88039bd75cafe9d9918aa8256ac62eb309019e6d01721e715449777d9a2`.

## Elementary cutoff

Let theta = 21/40 and A = a^theta with a > 0. Then A^40 = a^21.

- A >= 2 is equivalent to a^21 >= 2^40.
- 6A <= a is equivalent to 6^40 <= a^19, using a > 0.

At a = 64, exact integer arithmetic gives:

- 64^21 = 85070591730234615865843651857942052864 >= 1099511627776 = 2^40.
- 64^19 = 20769187434139310514121985316880384 >= 13367494538843734067838845976576 = 6^40.

Both a^21 and a^19 increase for a >= 64. These comparisons therefore prove the stated inequalities for **all** such a; this is not an inference from a finite sample. The two displayed integers in the reviewed file are correct.

## Eventual quantifier

The reviewed file explicitly supposes the analytic theorem holds for every x >= X0, so its original N >= max(64, ceil X0) is valid under that normalization.

For a convention-independent statement of “for all large x,” use the slightly stronger choice

`N >= max(64, ceil X0) + 1`.

Then every natural a >= N satisfies a >= 64 and a > X0. Since the endpoint argument gives x = L-1 >= a, one has x > X0. This meets either a strict or non-strict threshold convention, without changing the exponent, interval, or constant.

The target only asks for an eventual natural statement. It does not require any claim for the finite prefix below N. The fixed witness c = 3/100 is independent of a and of X0.

## Strength of the analytic input

The non-strict inequality

`pi(x+x^theta)-pi(x) >= (9/100) * x^theta / log(x)`

already suffices: log(x) > 0, the interval inclusion, and h <= 3A give Mangoldt mass >= (3/100)h. Root reports independently checking the stronger strict inequality in the original paper. This narrow reviewer did not repeat that PDF inspection.

The value 64 is only an explicit threshold for the elementary transfer inequalities. It is **not** an explicit effective threshold for the BHP theorem. The verified Lean analytic input remains missing.

## Verification scope

I used trusted local Python only for exact integer arithmetic and file hashing; no repository executable, Lean, Lake, official checker, workflow, or external service was run. This is an independent ordinary mathematical check of the cutoff and quantifiers, not verification of a complete Lean proof.

