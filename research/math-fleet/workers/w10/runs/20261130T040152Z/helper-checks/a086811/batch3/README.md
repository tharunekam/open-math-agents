# Generic cyclotomic numerator parity

This module assembles the actual divisor partition, cyclotomic coefficient
equality, and finite parity-sum helper into two new integration declarations.
Its main conclusion is

\[
2\mid\sum_{d\mid M}\frac{M}{d}
\left([X^n]\Phi_d+[X^n]\Phi_{dq}\right)
\quad\text{in }\mathbb Z.
\]

Every `M/d` is computed as an exact natural-number quotient before casting
to the integers. The assumptions are `M>0`, `4|M`, an odd prime `ell` with
`ell|M` and `ell^2` not dividing `M`, a prime `q` not dividing `M`,
`n<2*ell`, and `n<q`.

The final theorem assumes no finite-set partition, paired-weight identity,
or coefficient congruence. The combined helper proofs establish all of them.
The tuple `(M,n,ell,q)=(24,4,3,5)` satisfies the numerical assumptions, so
the statement has concrete nonvacuous instances.

## Two new declarations

- `coefficient_pair_eq_on_representatives` derives every input of the
  coefficient bridge from membership in the actual representative set.
  In particular, `d*ell|M` and `q` not dividing `M` give `q` not dividing
  `d*ell`.
- `two_dvd_cyclotomic_numerator` obtains the concrete partition/weight data,
  turns exact coefficient equality into divisibility of the paired
  coefficient difference by two, and invokes the finite parity-sum theorem.

Both have explicit expected-type guards with absolute references to the
source declarations.

## Verification status

**The combined integration source awaits its own hosted Lean check.**
Independent mathematical/source review is recorded separately. All three
component versions embedded here have now passed real pinned checks:

| Component | Selected source declarations and guards | Hosted evidence |
| --- | --- | --- |
| Original `ParityPairing.lean` | 6 declarations + 6 guards | [Run 46351881844](https://github.com/tharunekam/open-math-agents/actions/runs/46351881844) |
| Corrected `TruncatedCyclotomicPair.lean` | 8 declarations + 8 guards | [Run 46353128720](https://github.com/tharunekam/open-math-agents/actions/runs/46353128720) |
| `DivisorPairing.lean` | 10 declarations + 10 guards | Same second run |

Each component compilation exited zero, with every requested axiom report
contained in `propext`, `Classical.choice`, and `Quot.sound`. The first run's
original coefficient version failed on a namespace collision; this assembly
uses the corrected, subsequently checked version. A component pass does not
establish the new integration theorem's compiler status.

## Frozen standalone source

`NumeratorParity.lean` imports only `Mathlib`. Its component files are copied
verbatim into `components/`. The assembly removes exactly their leading
`import Mathlib` line, preserves every remaining byte, adds inert boundary
comments, and appends the exact new `IntegrationTail.lean`.

`ASSEMBLY.json` records the full original hashes, embedded body hashes, byte
ranges, line offsets, tail hash, and final source hash. Reproduce the file with

```bash
python3 -I assemble.py
```

| Compiler input | SHA-256 |
| --- | --- |
| `NumeratorParity.lean` | `44306482ba58d14bfb3bcf8a6d486d31a05724aa29431513c5ce49a4a5f96099` |
| `NumeratorParity.guard.lean` | `7fe8b05566e352a26904a65482b237a154bf674ea942786be91304966bc37c69` |
| `NumeratorParity.declarations.json` | `9fc4d520958bc589c15c643fdc49a7e7b6e2f3a9eededec1de7d48607f66adf4` |

The dependency pin is Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474` with Lean `v4.33.1`.
Historical comments within preserved components describe their creation-time
status; the source-bound hosted reports determine their subsequent status.

## Scope

This is generic arithmetic and polynomial support for integrality in
`tharunekam/open-math-agents`. It does not instantiate `M=n*primorial n`,
select a Bertrand prime, normalize the rational A086811 formula, handle the
index-two endpoint, or prove nonnegativity. It makes no official-checker,
catalogue-acceptance, novelty, or exact-target ownership claim. The existing
target owner retains the specialization work.
