# Independent review: finite potential and adaptive schedule

**Verdict: the six public helper statements and their exact derived verifier inputs pass independent source and mathematical review. Kernel status: uncompiled; zero new Lean checks.**

This review binds the files below. At review time these are local publication-preparation bytes; any later repository commit must preserve these exact identities. The complete theorem and guard text was inspected, rather than inferring a verdict from the author's manifest.

## Frozen content

| File | SHA256 |
|---|---|
| `FinitePotentialChoice.lean` | `993f20101df28956f8b00bdc0266075b58c1d589c867ea2b9d1b3be4a7e34773` |
| `FinitePotentialChoiceGuard.lean` | `61163ed044b568e25f3a9b8ebdece34ca788180b53791d8dda0f6eb88c39f6cb` |
| `FinitePotentialSchedule.lean` | `926189ba874d22b2f39ec3aa6a99e41d8ff0cad7033290d619e7cf5886dc7bca` |
| `PotentialLoadBound.lean` | `ee117283740e0420fb9ae289216feab67087a6b2f29503ff8fa5e21cf82c5afc` |
| `AdaptivePotentialComposition.append.lean` | `ed8fccf17e67d53da7b95ed7eeb0fb55aa05b70fdc0014734efd5cc4bd06f0a3` |
| `verifier-input/source.lean` | `c6ea54a6a76fd084418f6502b062f75bb760e6f4dd41e79a93fc538e17cddfc9` |
| `verifier-input/guard.lean` | `0bce013edd421c6da30e3581ca2a15f4fade7f1efe5e73c97658395829343915` |
| `verifier-input/declarations.json` | `ccd3aa8822ecf594daa1d9bb2ef6bf0c52db31a6db76921edfc05f1ca7cd0a4d` |

## Mathematical audit

The potential is the exact finite sum `sum exp((load - 2*credit)/W)` with `W>0`.

1. **One-test centered estimate.** For an increment `c` between zero and `W`, convexity between zero and one yields `exp(c/W) <= 1+2c/W`, using `exp 1 < 3`. Summing over the option pool and applying its unnormalized mean bound gives `card(P)*(1+2*allowance/W)`. Multiplication by the positive `exp(-2*allowance/W)` and the general inequality `1+x <= exp x` finishes the centered bound. No division by pool size occurs; the empty pool is covered. The allowance-nonnegativity premise is harmless and is not needed by the final cancellation inequality.
2. **Total average potential.** Each updated exponential factors into its current positive weight and the centered increment exponential. Exchanging the two finite sums and applying the preceding bound gives the sum of updated potentials at most `card(P)` times the original potential. Current loads and credits may be arbitrary real numbers. There is no independence assumption between tests or increments.
3. **Existence of a nonincreasing choice.** If every element of a nonempty finite pool had strictly larger potential, summing those strict inequalities would contradict the average bound. Nonemptiness is required exactly here. An empty test set gives zero potential and remains valid.
4. **Finite adaptive induction.** `Good(t)` retains the initial potential bound and stage validity whenever `t<=horizon`. Before the horizon, the one-step premise applies to the valid bounded state and produces a legal next state with no larger potential. After the horizon, the state is retained; stage validity is no longer demanded. This handles horizon zero. Legality is explicit: the proof never infers it from the scalar potential bound.
5. **Load extraction.** A selected exponential term is positive and no greater than the total potential. From total potential at most positive `C`, monotonicity of the exponential and `exp(log C)=C` imply `(load-2credit)/W <= log C`. Positivity of `W` gives `load <= 2credit+W*log C`. No sign assumption on the current load or credit is missing.
6. **Analytic-to-adaptive composition.** At every stage-valid state within the initial potential bound, the availability premises supply a nonempty option pool, bounded increments, and a mean credit estimate. The analytic lemma selects an option with nonincreasing potential. The separate update premise preserves stage validity and realizes exactly the stated load and credit changes on the tested coordinates. Finite-sum congruence transfers the analytic inequality to the updated state, giving the induction hypothesis. The premise does not assume an already completed schedule.

## Exact statement and assembly audit

All six main declarations have explicit named guards using the intended root-qualified source references. The final analytic-choice guard writes out both exponential sums, so the meaning of the `potential` definition is covered. The wrapper guards preserve the stage-validity premises and conclusions; the load guard preserves both positivity assumptions.

The derived source and guard were independently reconstructed from the frozen component files. Every retained nonblank line agrees exactly with that reconstruction. The only operations are removal of later duplicate `import Mathlib` lines, extraction of the original guard sections, removal of `#print axioms` commands, and concatenation in dependency order. No proof or statement line changed. The source has one initial import; the separate guard has none.

The pure `assembled_bytes` function from the exact reviewed w10 adapter at `23d1ce8a6dbfe829ad749cb226b05e92c54b0160` accepted the derived inputs and all six declaration/guard pairs. It generated twelve audit reports to be demanded from Lean. The assembled SHA256 is `cf1481e90401996a29dfac9e19cb61a6ab569636b4e1bcc035937a8214f1f644`; audit-suffix SHA256 is `761425684095066949346e386be13df0fa7f639b01cf08b6fcf2e56876d27b5a`. This is an input compatibility result, not a compiler execution.

## Remaining work and provenance

A real compiler invocation must still validate every tactic/API application, including convexity coefficient arguments, the exponential numeric bound, division-order lemmas, finite-sum normalization, the dependent recursion, and all guards. The review found no further definite source defect; that assessment does not certify elaboration. Actual axiom reports remain pending. Any proof repair must preserve the intended guard types and receive a refreshed exact-byte review.

These generic helpers formalize the potential-selection and induction portions of the ordinary H2 argument reviewed at owner-repository commit `1b3d03c391b7b7231d7669f2396f86eb45263115`, path `research/math-fleet/workers/w05/reviews/20261130T0331Z/erdos743/H2_MATH_PROOF_AUDIT.md`, SHA256 `49d3edfeadbe28f804ccd61bafd694c6335ed9d816bfc56ebdf0c5ad73c13a17`. They do not close the exact target reduction at commit `528f38f78a24a16b211dc1bb4b27fe3e1b376221`, blob `66668b714da69477fcc672afcba8906d04f32be6`.

The graph cuts, token/fiber identities, legal matching-pool construction, row/column credit bounds, parameter eventuality, and final guest reconstruction still require an exact H2 application. The helper provides those obligations with a reusable conditional selection and scheduling theorem; it does not conceal them as a completed target proof.

Only the specified project artifacts and the owner-repository verifier were inspected. The local compatibility check executed no Git/network subprocess and no Lean command. No remote mutation was performed by this reviewer.

## Revision 2: concrete namespace repair

The exact component and derived source above include one identifier repair: `Real.convexOn_exp.2` became `_root_.convexOn_exp.2`. Reversing that one occurrence reproduces both previous frozen SHA256 hashes exactly. Every proof statement and guard is unchanged.

This change follows independently read same-repository API examples at commit `3203d50bc2849586d20b24686804382926d0bab6`: `proofs/mo-201889.lean`, blob `32b16d73e758cfb6fdb773942b54fcee443936cb`, and `proofs/mo-311755.lean`, blob `f5bbeaf9b4f32b6a19be9dfec94080eb9a016022`, use global `convexOn_exp.2` without opening `Real`. `proofs/mse-3290080.lean`, blob `b91024402922de3b71bb6da46e4824eefb319448`, supports the existing names `Real.exp_one_lt_d9` and `Real.add_one_le_exp`. This narrows a concrete API risk but does not replace compilation.

The verifier implementation at newer commit `a868b1b36b8a454cede7e0b803dce14e944a251a` was independently fetched and found byte-identical to the reviewed workflow, adapter, and tests. The compatibility result therefore extends to that unchanged implementation. Its separate A086811 run does not compile these potential helpers.
