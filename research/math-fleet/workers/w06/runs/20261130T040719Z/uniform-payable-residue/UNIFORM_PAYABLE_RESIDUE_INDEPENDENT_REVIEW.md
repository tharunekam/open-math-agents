# Independent review: uniform payable residue

**Verdict: source and mathematical review pass. Kernel status: uncompiled.**

This review binds revision 2 of the four-declaration helper extension. It records zero new Lean checks and makes no catalog-completion claim. The four author-written statement guards were independently compared with the intended statements; that source comparison is not a compiler result.

## Frozen evidence

| File | SHA256 | Bytes |
|---|---|---:|
| `BoundaryCarry.lean` | `19b10e83768b00b391f2f7b4a6ec038dc829bb91abc9cdf25edb7a3ae60f5a1b` | 5514 |
| `UniformPayableResidue.append.lean` | `b187dbc1f62ecf82f20b535395012f0f9b510313c90b62656d3a0be65ed099c8` | 6475 |
| `UniformPayableResidue.lean` | `ffe0e60bbe0d773432fdbeda8eeac827fbb9932ec149eca68c33f400c9e2614f` | 11989 |
| `UniformPayableResidue.guard.lean` | `af8552ec03a1344159fac5d14768c59cf28be6abf3e02652fce364b036d43ce5` | 2180 |
| `UniformPayableResidueAudit.lean` | `43aeeaea6e207528fb637d2094614b56926990c6055e7439bca6933b475380c6` | 14169 |
| `UniformPayableResidue.declarations.json` | `ce224f820094851c4513400f017f01edb09b5763433ad138a054973ebf7f8358` | 711 |

The exact 5514-byte prefix is the owned-repository source `research/math-fleet/workers/w10/reviews/20261130T0226/w06-boundary-carry/BoundaryCarry.lean` at commit `c5d8bcb83f815fd6bb5e8e19ae830681c58f075d`, Git blob `db754515751af31d1427723b99320b97db6a4f1b`. Its SHA256 is listed above. Byte comparison confirms that the standalone source is exactly prefix plus extension and that the audit is exactly standalone source plus guard appendix.

## Mathematical audit

1. **Quotient successor payment.** From `p^e | q+1` and Catalan divisibility `(q+1) | centralBinom q`, the quotient binomial has valuation at least `e`. The checked boundary identity transfers this lower bound to `centralBinom(p^e*q+j)` because the remaining terms are nonnegative. This permits `e=0`; it never divides by a potentially zero quotient.
2. **Uniform payable residue.** Write `P=p^e`. The assumptions imply `P>0`, `p|P`, and `j<P`. From `P^2 | (n-j)+P`, one first obtains `P | n-j`. Writing `n-j=P*q` and cancelling the positive `P` gives `P | q+1`. Hence `p` cannot divide `q`; in particular `q` is nonzero. The multiplicative valuation is exactly `e`, and the first theorem pays it. The condition `j<n` handles natural subtraction. The argument includes `p=2`.
3. **Whole-window payment.** The assumptions `j<L<p` and `L<=n` make every factor `n-i`, for `i<L`, positive. If another offset were divisible by `p`, subtracting the two factors would give a positive multiple of `p` strictly smaller than `p`. Thus only offset `j` contributes, the complete descending-factorial valuation is exactly `e`, and the binomial pays it. The use of the product-factorization theorem has the necessary nonzero hypotheses.
4. **Explicit progression.** For every natural `t`, including `t=0`, `P>=2` makes `n=P^2*t+P*(P-1)+j` greater than `j`. The exact identity `n-j+P=P^2*(t+1)` supplies the residue hypothesis. No negative natural residue or tacit subtraction convention is used.

## Source and guard checks

All four guards repeat explicit intended types and refer to the intended declarations by root-qualified names. The guard appendix prints axioms for each new declaration and each named guard. The declaration list pairs the same four theorem names with their respective guards. The unchanged prefix is not counted as a new result. No placeholder proof, new axiom declaration, native-decision shortcut, or executable external-input mechanism occurs in the new extension or guards.

One concrete tactic fragility was corrected before this freeze: the progression identity now uses `simp only [Nat.add_sub_cancel, hsquare]`, ensuring both square occurrences are normalized before the following calculation. This changed proof bytes while preserving all four statements and guards.

## Remaining compiler obligation and scope

The exact audit file still needs a real Lean invocation under the agreed pinned runtime, followed by inspection of its exit status, diagnostics, and all eight actual axiom lists. The checked prefix does not certify these new proofs. Any repair must preserve the reviewed guard types and receive refreshed byte bindings.

This extension establishes local payment at one prime and explicit representatives. It does not formalize the full finite CRT assembly, construct a simultaneous all-prime endpoint, or solve the Erdős 396 target. Only the specified repository and this session's project artifacts were accessed for this review. No repository mutation was performed by this reviewer.
