# A086811: integrality at every index n >= 2

This candidate contains a complete proof script for the **integrality conjunct**
of the catalogue expression. Its final theorem has exactly the assumptions
`2 <= n`, `q.Prime`, and `n < q`; no coefficient identity, divisor pairing, or
additional arithmetic hypothesis remains.

Writing `M = n * primorial n`, the root-qualified final guard checks the literal
statement

\[
\forall n,q\in\mathbb N,\quad
2\le n\land q\text{ prime}\land n<q
\quad\Longrightarrow\quad
\exists z\in\mathbb Z,\quad
M\sum_{d\mid M}
\frac{[X^n]\Phi_d+[X^n]\Phi_{dq}}{2d}=z,
\]

where the displayed average is interpreted in `Q`, exactly as in the catalogue.
The new sources still require native Lean compilation and the complete
declaration audit. Ordinary mathematical review and source validation do not
establish kernel success.

General nonnegativity remains a separate unresolved requirement of the original
catalogue conjunction. This formalization candidate is not a claim of a new
ordinary mathematical result or of catalogue acceptance.

## What completes the reduction

The normalized polynomials are `C_1 = 1-X` and `C_d = Phi_d` for `d != 1`.
Their divisor product is `1-X^d`. Each has constant coefficient 1, so this
identity lies in the commutative group of units of integer formal power series.
Multiplicative Mobius inversion gives the exact identity

\[
C_d=\prod_{j\mid d}(1-X^j)^{\mu(d/j)}.
\]

Every exponent is `-1`, `0`, or `1`. The three finite-factor lemmas show that
the corresponding finite polynomial agrees with the series through degree
`n`. Factors with `j > n` contribute 1 through that degree. Reindexing the
remaining product gives precisely the finite Euler product on positive parts
`1,...,n` used by the partition expansion.

For prime `q > n` with `q` not dividing `d`, each relevant Mobius exponent at
`d*q` is the negative of the exponent at `d`. The coefficient pair therefore
equals the finite Euler pair, with no expansion hypothesis. The restriction
`n >= 2` accounts for the changed coefficients of `C_1` at degrees 0 and 1.

The partition-dependent prime toggle then proves the required numerator parity
for `n >= 5`. The exact values at `n = 2` and `n = 3`, together with the checked
even-index theorem at `n = 4`, cover all remaining allowed indices.

## Source inventory

The bundle has **28 Lean source modules and 198 named declarations**.

| Component | Named declarations | Scope |
|---|---:|---|
| The 22 preceding partition-stage modules | 154 | Exact normalization, all-even integrality, the finite partition expansion, the actual support-prime toggle, finite Euler parity, and the `n=3` endpoint. |
| `SeriesPrefix` | 16 | Coefficient-prefix algebra for formal power series, reciprocal uniqueness, and explicit units with constant coefficient 1. |
| `NormalizedCyclotomicUnits` | 9 | The normalized divisor product and its exact multiplicative Mobius inverse in the group of series units. |
| `SeriesEulerFactor` | 8 | Finite factors for exponents `0`, `1`, and `-1`, including every truncation bound `n >= 0`. |
| `CyclotomicPartitionBridge` | 9 | Divisor and range reindexing, truncation of large factors, and the actual cyclotomic coefficient-to-partition identity. |
| `AllIndexIntegrality` | 2 | Integrality for `n >= 5`, then for every allowed `n >= 2`. |
| `AllIndexGuards` | 0 named declarations | Root-qualified normalized-prefix and coefficient interfaces, plus the literal catalogue integrality statement. |

All 22 preceding source files are copied byte-for-byte from the successful
partition-stage bundle at commit
`e58d580d4b9968762a997f25470607a1a381349c`, manifest
`23daa53a7b3fecedba4acb2cbd523ac0c2af79f2fb26f22cdfe2f561a7624ad0`.
[Run 46359691452](https://github.com/tharunekam/open-math-agents/actions/runs/46359691452),
job `141651820741`, returned `kernel_checked_helpers`: all 22 modules and the
generated audit compiled successfully, and all 154 declaration reports used
only the allowed dependencies. The complete target list and all 22 source
hashes were checked against the actual output.

That result includes the actual partition-dependent divisor toggle, the finite
Euler-model parity theorem, and the exact value `b(3,q)=6`. Earlier failed
sources and manifests remain preserved with their diagnostics. The new 44
named declarations in this larger bundle still require their assembled check.

The preceding 17-module stage passed its compiler checks and complete
114-declaration audit in
[run 46357410448](https://github.com/tharunekam/open-math-agents/actions/runs/46357410448),
at commit `e4a884b2acd629840d40532801c87c9a497bd891` and manifest
`24379472803db0b6fb1e3318a855fa241b1912128c87e6c294ef58da44f59635`.
That result includes the literal all-even-index integrality theorem.
Prior checked stages and ordinary source reviews do not replace verification
of this exact assembled bundle.

## Existing-runtime verification

Use an already prepared POSIX runtime with Python 3.9+, native Lean 4.33.1 at
commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474` with its pinned prebuilt dependencies.
From this bundle directory:

```bash
python3 verify_lean.py \
  --project /absolute/runtime/project \
  --runtime /absolute/runtime \
  --lean /absolute/native-toolchain/bin/lean \
  --output /absolute/new-w07-integrality-evidence
```

The runner does not install packages, download files, invoke Lake, modify
Git or runtime sources, print environment contents, or upload results. It uses
the existing `runtime.lock` with a shared nonblocking lock. The output directory
must be new and outside both the runtime and bundle. No verified connection to
the user's device has been observed; the command is not evidence of a device
run.

`python3 verify_lean.py --validate-only` checks the complete fixed source
inventory and hashes without a runtime. The separate `--check-environment`
mode verifies the native compiler and known public dependency graph without
compiling the candidate. Additional dependencies of a larger project are
excluded from the import path and report.

## Audit and evidence

The only runner changes from the partition stage are the fixed module, import,
guard, namespace, and section lists, plus the final audit import. The repeated
`SeriesCoeffEqThrough` namespace blocks use the existing inventory parser.
No declaration-form, runtime, environment, locking, path, privacy, timeout, or
axiom-checking logic has changed.

The generated audit prints dependencies for every one of the 198 named
declarations. Only `propext`, `Classical.choice`, and `Quot.sound` are accepted.
All guards refer to declarations through their fully qualified research names,
and the final guard writes the catalogue formula explicitly.

The authoritative result is `verification.json` together with sanitized
`logs/*.log`. A successful check requires `status: kernel_checked_helpers`,
zero exits for every module and the generated audit, and all 198 complete
acceptable declaration reports. Even after such a result, the original target
still requires its general nonnegativity conjunct and an official complete
target checker verdict.
