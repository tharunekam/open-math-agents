# Independent review: finite prime payment by CRT

**Verdict: all five new statements pass independent source and mathematical review. Kernel status: uncompiled, including the uniform-residue dependency.**

This review binds one explicit product-period definition, five public theorems, and five named statement guards. The construction invokes finite CRT and binary CRT; it does not assume the existence of the desired residue class as a premise.

## Frozen identities

| File | SHA256 |
|---|---|
| `FinitePrimeCRT.append.lean` | `092160acda65c5dda71d713f29190f980374287fcfe5619d5c7ba9cfca92c770` |
| `FinitePrimeCRT.lean` | `2b8a0599ecb154e7d8cc880cbce803a88b51bbbc680cef814567339af77cba45` |
| `FinitePrimeCRT.guard.lean` | `bf0a58198f49190475265b5f7d50f5a5d0a625372fced7cac5636e20abd18c06` |
| `FinitePrimeCRTAudit.lean` | `4d0bd8f73d85b184e5b4aeaa02f2718e88ee3ef78334fa9c8eb7807f175de7ce` |
| `FinitePrimeCRT.declarations.json` | `b6a5694863786bcf2afdf906ba294ac9f7c6b8f08f76382615503f68dfb8cfe0` |

The standalone source is exactly the unchanged 11989-byte `UniformPayableResidue.lean` prefix with SHA256 `ffe0e60bbe0d773432fdbeda8eeac827fbb9932ec149eca68c33f400c9e2614f`, followed by the frozen extension. The audit is exactly standalone source plus its guard appendix. These byte equalities were independently checked.

## Proof audit

**Generic prime-power CRT.** Every selected prime is positive, hence all its natural powers are nonzero. Distinct primes are coprime, and raising either side to arbitrary natural powers preserves coprimality. The independent alignment modulus `M` is coprime to each selected prime power, hence to their finite product `Q`. Finite CRT gives the selected congruences; binary CRT combines them with the alignment residue. Since `M*Q>0`, reducing the witness modulo `M*Q` produces `A<M*Q`. Divisor projection preserves the alignment congruence and every selected congruence. The empty product is one, and exponent zero produces modulus one without invalidating the construction.

**Payment transport.** Put `P=p^e`. The hypotheses give `j<L<p<=P` and `j<n`. The canonical residue `P*(P-1)+j`, after addition of `P-j`, becomes `P^2`. Thus the stated congruence implies `P^2 | n+(P-j)`. Because both `j<=P` and `j<=n` hold, the latter number equals `(n-j)+P`. This is exactly the previously reviewed uniform-window hypothesis, so the whole window valuation is exactly `e` and is paid by the central binomial coefficient. The proof does not silently treat truncated natural subtraction as integer subtraction.

**Avoidance transport.** Congruence to `p-1` modulo `p` gives `p | n+1`. If a factor `n-i` with `i<L` were also divisible by `p`, subtraction would make `i+1` divisible by `p`; but `0<i+1<=L<p`. Every factor is positive when `L<=n`, so the product-factorization identity applies and its total valuation is zero. The lemma also covers the empty window `L=0`.

**Exact combined class.** Disjointness of the paid and avoided prime sets is used in the finite product identity and in the branch of the chosen exponent/residue functions. The resulting period is literally

`T = M * product(p in paid, p^(2*e(p))) * product(p in avoided, p)`.

Each lift `n=A+T*t` is congruent to `A` modulo `T`, hence modulo the alignment modulus and each selected prime power. For any lift with `n>=L`, the payment or avoidance transport lemma applies at every selected prime. Different primes may prescribe the same offset; their moduli remain coprime, so this does not create a conflict.

**Explicit arbitrarily large endpoints.** The normalized class witness `A<T` implies `T>=1`. The chosen lift `n=A+T*(B+L+1)` satisfies `n>=B+L+1`, hence `B<n` and `L<=n`. Its required finite collection of payments follows directly from the class theorem. There is no extra existence or infinitude assumption.

The reviewed boundary cases include empty selected sets, `M=1`, unrestricted natural alignment residue, zero exponents in the generic CRT lemma, the prime 2 when `L=1`, repeated offsets, and every natural threshold `B`. The paid-prime exponents in the window theorem remain explicitly positive.

## Guard fidelity and concrete APIs

Each of the five guards repeats the intended explicit type and applies the matching source theorem by a root-qualified name. The main class guard writes the period product out literally, so a weakening of the `paymentPeriod` definition cannot silently weaken that guard. There are ten source/guard audit-print requests. Dependencies in the unchanged prefix are not counted as five additional results.

The concrete CRT call shapes were independently checked against owned-repository source examples at commit `099722dca5e971ba29f07a895f7290f7c256ce93`: `proofs/oeis-a260576.lean` (blob `911c55b0f817a90de5929285f1abd77c48ab1bd0`), `proofs/oeis-a088212.lean` (blob `4616fc6ed99c789b7e3582f91f008b5fba8589c0`), `proofs/oeis-a182208.lean` (blob `7355691ca054ca7787d7209396f9b529b48d95c4`), and `proofs/oeis-a253258.lean` (blob `58d4e89909cd9049e6149cf59d74f20e281e4121`). These support finite/binary CRT argument order, returned witness properties, product coprimality, power coprimality, and congruence divisor transport. A separate reviewer also checked that seam. Source usage is not a substitute for pinned-runtime elaboration.

## Deterministic verifier intake

The standalone source already meets the reviewed adapter's source policy. Removing exactly the ten `#print axioms` lines from the separate guard produces guard SHA256 `ddf32abaae0958f39f136fa1611efa483bbe29e62fd7a913b4cfba09bb316d74`, Git blob `05f8dd3ffdc5acb3e45776b1ba9f38a70268c90a`, with every theorem type and proof unchanged. This exact deterministic pair passed the adapter's pure input-policy/root-reference/assembly function. Its assembled SHA256 is `ffc07ad5fb6e7c8eedda716f15eaab243593b40438efb138aff2e76c1641e06c`; the generated suffix demands ten actual axiom reports.

The intake check used the implementation at `23d1ce8a6dbfe829ad749cb226b05e92c54b0160`, independently confirmed byte-identical at `a868b1b36b8a454cede7e0b803dce14e944a251a`. A later published intake must match these exact hashes; no publication commit is asserted by this report.

## Remaining scope

The exact source still needs real Lean compilation and actual allowed-axiom reports. Any compiler repair to the uniform-residue dependency requires explicit reassembly and refreshed hashes; it must not silently modify this frozen prefix.

This result controls precisely the specified finite sets of primes, all larger than the window and coprime to the alignment modulus. It does not control other prime divisors of the window or construct an endpoint whose complete descending factorial divides the central binomial coefficient. It therefore remains compatible with the earlier obstruction to an entire fixed progression guaranteeing global divisibility.

No numerical scan, Lean invocation, workflow rerun, remote mutation, or external-source access was performed for this review. Only the specified repository and current project artifacts were used.
