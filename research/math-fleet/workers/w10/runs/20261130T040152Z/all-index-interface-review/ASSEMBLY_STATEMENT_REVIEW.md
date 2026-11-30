# Independent review of the standalone all-index prototype

**Reviewer role:** Independent assembly and statement reviewer  
**Repository scope:** `tharunekam/open-math-agents`  
**Verdict:** The prototype preserves the exact selected source bodies and states the intended interfaces in its guards. **This is a provenance and statement review only; the known-failing prototype is not approved for another verifier request.**

## Exact reviewed prototype

| Artifact | Bytes | SHA-256 |
| --- | ---: | --- |
| `AllIndexStandalone.lean` | 148975 | `324a23a594dfd703782353bef3af506cb4fe0724ee071fe5a03654c79a74e375` |
| `AllIndexStandalone.guard.lean` | 1940 | `0af3af4b1a61008040777473baaa9969fbf0e515c601cc10581e05dadee1f82b` |
| `AllIndexStandalone.declarations.json` | 507 | `01a901f710cf64bcca95eefc34cc44feff13886660b12ece8b1d9544cec8d9a5` |

The source has 3445 lines. Its 27 components consist of the exact 22-module source inventory at `e58d580d4b9968762a997f25470607a1a381349c`, followed by the five exact candidate modules at `fa72b48cb0952efd84735743f7e7c5915cbb94bc`. The repaired owner source was inspected separately and was not substituted into this prototype.

## Independent byte reconstruction and module scope

I independently reconstructed the complete standalone file in memory from the immutable input files, without executing the assembly script or writing its outputs. The reconstruction equals all 148975 supplied bytes.

The checks establish:

- Every component equals its immutable input and matches its recorded SHA-256 and Git blob.
- The first 22 entries preserve the original manifest order; the five candidate modules follow in dependency order.
- All 57 local imports resolve to preceding exact components.
- The five original `Mathlib` header lines are explicitly consolidated into one identical `import Mathlib` header.
- Every byte after each component's initial import header is unchanged.
- All body hashes, sizes, byte intervals, first-line offsets, and wrapper records match.
- Each component is enclosed in a named **section**, not a namespace. Public declaration names are not prefixed or renamed.
- The wrapper restores each component's local opens and section state before the next body. All original namespaces and noncomputable sections close within their own bodies.

The directive inventory contains no private declaration, top-level option change, local instance/notation command, added axiom, proof placeholder, native shortcut, or executable elaborator command. Markdown headings occur inside documentation comments. The catalogue statement containing its unfinished `main` theorem is reference-only and is not an assembled component.

The source is within the unchanged 262144-byte limit. The manifest selects three source declarations and three guards, within the unchanged 32-declaration limit. The underlying 198-name inventory is source bookkeeping; this prototype is not a 198-declaration verification result.

## Expected-type guard review

All three guards use named declarations, explicit expected types, and direct root-qualified applications of the intended source declarations.

1. **`finite_euler_pair_expected`** has explicit natural-number parameters `(n d q)`, hypotheses `2 ≤ n`, `0 < d`, `q.Prime`, `n < q`, and `¬ q ∣ d`. Its left side is the literal sum of the two integer cyclotomic coefficients. Its right side is the sum of the two finite Euler products with opposite Möbius exponents, followed by coefficient extraction at degree `n`. The parameter order matches `cyclotomicPair_eq_finiteEulerPair` exactly.
2. **`ge_five_literal_expected`** has only `(n q)`, `5 ≤ n`, `q.Prime`, and `n < q`. It states an integer witness for the literal rational divisor sum; it assumes no expansion, pairing, or parity identity.
3. **`all_indices_literal_expected`** has only `(n q)`, `2 ≤ n`, `q.Prime`, and `n < q`. Its conclusion is

   \[
   \exists z\in\mathbb Z,\quad
   (n\,\operatorname{primorial}(n))
   \sum_{d\mid n\operatorname{primorial}(n)}
   \frac{[X^n]\Phi_d+[X^n]\Phi_{dq}}{2d}=z,
   \]

   with the cyclotomic polynomials, division, and outer equality over the rationals.

I compared this last expression with the exact catalogue definitions `M` and `b`, and with `scaledCyclotomic`. The divisor set, factor, coefficient indices, denominator, casts, and quantifier hypotheses agree after expanding `M`. The guard is definitionally the intended integrality conjunct. It does not include the catalogue's nonnegativity conjunct and does not establish catalogue acceptance.

## Existing owner guards cover the essential final interfaces

The owner integration's [AllIndexGuards.lean](https://github.com/tharunekam/open-math-agents/blob/87fcf235792f97eece913ccd8410bf84ad600317/research/math-fleet/workers/w07/verification/AllIndexGuards.lean) was also inspected:

- Git blob: `1573519c550126d1ce8c574afcac065bbc8be658`.
- SHA-256: `62327b8ce0c4dd08072d083d8690d81ad34a88db7d10ef3e5f24cf6fe375dcd0`.
- Three anonymous examples explicitly check the normalized coefficient prefix, the literal integer cyclotomic-pair bridge, and the fully quantified literal rational integrality formula for every `n ≥ 2` and every prime `q > n`.
- The examples apply the intended root-qualified source declarations. The final example assumes no coefficient identity or parity premise.

There is no separate literal `n ≥ 5` example in that owner guard file. The source type of `scaledCyclotomic_is_int_ge_five` has been inspected, and that declaration is a native verification target. The owner's literal all-index conclusion also covers that range logically. The prototype's separate `n ≥ 5` guard is therefore supplementary to the essential final-interface checks.

A successfully completed repaired native run, with these guard bytes and the expected final source declarations and axiom reports independently verified, would already provide the requested literal all-index and core-bridge check. This review does not infer that success from source inspection.

## Known failure and owner repair boundary

The actual owner run `46360494839` at `87fcf235792f97eece913ccd8410bf84ad600317` used the five candidate modules byte-for-byte from `fa72b48`. Its evidence records compilation failure in `NormalizedCyclotomicUnits.lean`, before the final guard compilation and global axiom stage. This prototype retains those exact failing source bytes, so no second request for this source is approved here.

The separately supplied repaired `NormalizedCyclotomicUnits.lean` at `f38b0607bfc5c0a95542b3a2054762cd7514f667`, SHA-256 `78487db8b35368f13741a344ec5fe6fdcbef32723c6dd8ef767643f53ad8e347`, has exactly the three relevant changes:

- Add `Ne.symm hn1` for the residual `1 = n` conditional.
- Rewrite `normalizedCyclotomic 1` explicitly by reflexivity before the polynomial calculation.
- Give the finite product an inner `ℤ[X]` type before coercing the complete product to `PowerSeries ℤ`.

The last change is substantive elaboration control: the earlier expected `PowerSeries` type could elaborate a product of already coerced factors, making the intended product-coercion lemma ineffective. The repaired type states the intended polynomial product coercion explicitly.

The verification coordinator subsequently reported that run `46361403146` compiled the repaired `NormalizedCyclotomicUnits` and then failed in the next module, `SeriesEulerFactor`, because its local `open Polynomial` was missing. That later log was not independently re-read for this review. The report is consistent with the need for per-module section boundaries: an unscoped concatenation could inherit `open Polynomial` from the previous component and conceal the original module's scope defect. No such scope repair was introduced into this prototype, and no complete native success is inferred.

## Limits

No Lean invocation, repaired standalone assembly, verifier request, GitHub write, owner-file edit, or control mutation was performed in this review. The prototype is preserved as diagnostic and provenance material. No all-index native success, 198-declaration result, full nonnegativity result, or official catalogue verdict is claimed.
