# A086811: complete even-index integrality candidate

This separate bundle assembles the exact cyclotomic formula, the finite
coefficient argument, the actual divisor pairing, primorial/Bertrand arithmetic,
and a symbolic proof of the `n = 2` endpoint. Its main intended conclusion is

\[
\forall n,q\in\mathbb N,\quad
n\ge2,\ \operatorname{Even}(n),\ q\text{ prime},\ q>n
\ \Longrightarrow\ \exists z\in\mathbb Z,\quad
\left(n\operatorname{primorial}(n)\right)
\sum_{d\mid n\operatorname{primorial}(n)}
\frac{[X^n]\Phi_d+[X^n]\Phi_{dq}}{2d}=z.
\]

The full catalogue statement also asks for integrality at odd indices and
nonnegativity at every index. This bundle does not settle that conjunction.
Its `n = 2` theorem proves the exact value `3` for every prime `q > 2`, including
nonnegativity at that one endpoint.

## Verification status

At assembly, this expanded bundle has **17 source modules and 114 declarations**.
All sources and their complete declaration inventory pass `--validate-only`.
That is a source-integrity check, not a Lean verdict. The assembled bundle still
requires its own native compiler run, literal target guards, and all 114 axiom
reports before its intended conclusion may be described as kernel checked.

The original five-module, 33-declaration baseline did pass those checks at
[selected-repository run 46353480310](https://github.com/tharunekam/open-math-agents/actions/runs/46353480310),
head `0645beacff0bcb7bdd1b0f75597edfd59225ac83`, manifest
`166439c03cf10cf2afae87f9fd5113db67099cf9ab7521d5ae5b6d7b30d75624`.
Its Lean files remain byte-identical. The subsequent 52-declaration stage was
copied with its compiler-driven `OddWeightSlice` noncomputable-section repair;
all nine copied stage files are byte-identical to that repaired manifest.
The repaired 52-declaration stage subsequently passed all ten compiler checks
and its complete axiom audit at
[run 46355178180](https://github.com/tharunekam/open-math-agents/actions/runs/46355178180),
head `73d94c27c5b29b2a1b3be86110e3b24dc54e4656`, manifest
`071a48317bff9fefd783b3299c04bd83485e664186f511754d6af26e2d90d515`.

The same-repository w10 components are copied exactly, with source commits,
Git blobs, and SHA-256 values in the manifest. `CyclotomicNumerator.lean` consists
of three local imports followed by the byte-identical checked integration tail.
Prior component checks support reuse; the assembled result receives a fresh run.
Only those proof sources are reused. Their previous runtime/bootstrap is not
copied or executed; this workflow compiles them in the isolated public Mathlib
project used for the w07 baseline.

## Contents and exact scope

| Modules | Declarations | Role |
|---|---:|---|
| The nine prior-stage modules | 52 | Exact rational normalization, cyclotomic base change, partition algebra, finite involution, odd-weight slice, and odd-prime supply. |
| `PrimeAvoidance` | 5 | Bounds the sum of distinct prime factors and produces an odd prime avoiding a positive normalized support. |
| `PrimorialArithmetic` | 6 | Supplies every numerical pairing hypothesis for the literal `n * primorial n` at even `n >= 4`. |
| `TruncatedCyclotomicPair`, `DivisorPairing`, `CyclotomicNumerator` | 40 | Reused polynomial coefficient agreement, actual divisor partition, and conditional numerator parity. All 40 declarations are audited. |
| `SmallIndexTwo` | 8 | Symbolic coefficient calculation and exact value at `n = 2`, for arbitrary allowed prime `q`. |
| `EvenIntegrality` | 3 | Closes numerator parity and exact-formula integrality for all even `n >= 2`. |
| `EvenGuards` | 0 named declarations | Root-qualified guards, including the literal catalogue formula with precisely the even-index hypotheses. |

The final guards contain no unproved coefficient equality, divisor-pairing,
prime-existence, or numerator-parity assumption. The proof modules must discharge
those requirements themselves. `PrimeAvoidance` supports the separate uniform
partition route; it is not needed to derive the even-index conclusion.

## Existing-runtime verification on a device

The runner never installs, downloads, invokes Lake, modifies Git/runtime sources,
prints environment contents, or uploads results. Use an already prepared POSIX
runtime with Python 3.9+, native Lean 4.33.1 at commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, and the complete pinned Mathlib graph
at `0df444a360eaa60ab8c11dca51a86af692955474`.

From this bundle directory, the proof-run command is:

```bash
python3 verify_lean.py \
  --project /absolute/runtime/project \
  --runtime /absolute/runtime \
  --lean /absolute/native-toolchain/bin/lean \
  --output /absolute/new-w07-even-evidence
```

The output directory must be new and outside the runtime and bundle. The runtime
owner supplies the existing regular `runtime.lock`; the runner opens it read-only
and obtains a nonblocking shared lock. Setup or cache changes must hold the same
lock exclusively. A native toolchain executable is required; manager shims are
rejected before invocation.

`python3 verify_lean.py --validate-only` needs no runtime. Add
`--check-environment` to the project/runtime/native-lean arguments to verify the
compiler, dependency revisions, tracked-source cleanliness, and prebuilt import
availability without compiling proofs or creating an evidence directory.
Additional dependencies of a larger existing project are not inspected,
imported, or included in the dependency report.

No verified execution connection to the user's device has been observed in this
session. A prepared command is not evidence that a device run occurred. Hosted
selected-repository checks and device checks must remain distinguishable in
reports.

## Guard, namespace, and axiom policy

The fixed filename/import allowlist includes only these modules. A bounded
inventory scanner accepts their exact namespace/section forms, including w10's
`Truncated.CoeffEqThrough` namespace and its named sections. It rejects unexpected
scope forms and derives each complete declaration name. The manifest enumerates
all 16 truncated-coefficient declarations, all 22 divisor-pairing declarations,
and both numerator declarations, alongside every other named declaration.

`EvenGuards.lean` imports the unchanged preceding guard modules and checks the
literal formula for both `n >= 4` and every even `n >= 2`. The generated audit
imports `EvenGuards` and runs `#print axioms` for every manifest target. Only
`propext`, `Classical.choice`, and `Quot.sound` are accepted.

The runtime, source-path, locking, process, privacy, timeout, and axiom policies
are otherwise the same as the reviewed prior runner. Direct native Lean uses
fixed `LEAN_NUM_THREADS=1` and explicit prebuilt import paths. Compiler logs redact
absolute paths. Sources are compiled only from copies in the new evidence
directory; no existing source or checkout is changed.

## Reading results

The authoritative local output is `verification.json` plus sanitized `logs/*.log`.
Only `status: kernel_checked_helpers` with every module and `AxiomAudit` exiting
zero records a successful check of the exact manifest. The status retains the
research-helper classification because this is a scoped contribution to the
unresolved catalogue conjunction, not the official complete-target checker.

Exit `0` also serves bundle validation or environment inspection; inspect `status`
to distinguish these modes. Exit `10` means unavailable/incompatible runtime;
`11` source-hash mismatch; `12` compile failure; `13` rejected axioms; `14` missing
axiom reports; `75` busy runtime; `124` timeout; `130` interruption. Invalid input
uses `2`, and infrastructure/I/O failure uses `70`. These failures are preserved
without being converted into a proof-success verdict.
