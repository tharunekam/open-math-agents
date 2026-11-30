# A086811: partition algebra and exact normalization

This public bundle advances the integrality part of the exact A086811 statement
in `tharunekam/open-math-agents`. It contains nine Lean modules and a bounded
verification runner. The full target includes nonnegativity, which remains
unresolved by this work.

The local task environment has no Lean runtime. The original five-module,
33-declaration baseline passed native compilation, root-qualified guards, and
the complete fixed-allowlist axiom audit in selected-repository
[run 46353480310](https://github.com/tharunekam/open-math-agents/actions/runs/46353480310),
at exact head `0645beacff0bcb7bdd1b0f75597edfd59225ac83` and manifest
`166439c03cf10cf2afae87f9fd5113db67099cf9ab7521d5ae5b6d7b30d75624`.
Those five Lean source files remain byte-identical in this extension.

The three new proof modules and their separate extension guards are pending
their own native run. The expanded bundle has 52 declarations. A successful
`--validate-only` result checks files and hashes; it is **not** a Lean verdict.
Only a completed `verification.json` with `status: kernel_checked_helpers`
establishes that these exact helper declarations passed the recorded compiler,
statement guards, and axiom audit. This is separate from official checker
approval or acceptance of the parent theorem.

## Implemented mathematical obligations

`ParityPairing.lean` supplies the earlier generic finite parity lemmas and the
reciprocal-pair identity. `PartitionAlgebra.lean` implements the actual algebra
used in the uniform partition argument:

- The coefficient table for the three Möbius exponents `-1`, `0`, and `1`.
- Exact equality of symmetrized partition contributions when every supported
  exponent changes sign: the two products are interchanged over the integers.
- Vanishing of both products when a positive-multiplicity part has exponent zero.
- Evenness of the finite divisor sum under an explicitly supplied sign-reversing
  pairing, including its zero-contribution remainder.
- Interchange of the finite partition/divisor sums, reducing coefficient-sum
  parity to the parity of each partition's divisor sum.

`WeightedNormalization.lean` implements the arithmetic endpoint independently of
cyclotomic-specific APIs. For any integer coefficient function `c`, it states

\[
2\left(M\sum_{d\mid M}\frac{c(d)}{2d}\right)
=\sum_{d\mid M}(M/d)c(d)
\]

as an exact rational equality with an integer right-hand side. It also implements
the reduction from integer weights to the unweighted odd-weight slice, and
extracts an integer witness when the integer numerator is even.

`CyclotomicBridge.lean` connects the integer coefficient function with the
rational cyclotomic coefficients using base change. Its `scaledCyclotomic`
definition is the exact catalogue formula with `M` expanded. It proves that
twice this exact formula is an integer, and reduces full integrality to evenness
of the integer numerator and nonnegativity to the sign of that numerator.
The first result holds for every natural `n,q`; no primality hypothesis is needed
for denominator clearing alone.

`FiniteInvolution.lean` constructs the representatives of a fixed-point-free
involution on a finite set of natural numbers by choosing its smaller elements.
It proves their disjointness and coverage and applies this directly to
admissible divisor subsets with a vanishing complement.

`OddWeightSlice.lean` defines the actual divisor sets selected by `(M/d)%2`.
It proves the even/odd partition and both integer weight congruences, reducing
the exact cyclotomic formula's integrality to the unweighted coefficient sum on
the literal odd-weight divisor slice.

`OddPrimeSupply.lean` supplies the unbounded arithmetic lemma that the sum of
odd primes at most `n` exceeds `n` for every `n >= 5`, using Bertrand's theorem
and strong induction. The separate argument that one such prime avoids a
partition's normalized support remains to be formalized.

`DeclarationGuards.lean` and `ExtensionGuards.lean` check the intended types of
the substantive reductions using root-qualified declaration names. The manifest
enumerates all 52 public declarations, including definitions; every one receives `#print axioms`.
One guard restates the pinned target formula literally, avoiding dependence on
its unfinished `main` theorem.

These files still require the finite partition expansion and the arithmetic construction of the
partition-dependent prime and divisor involution. They do not relabel those
remaining obligations as completed theorems.

## Existing-runtime device verification

Use Python 3.9 or later on a POSIX device with an **already prepared** runtime.
The runtime must contain a Lake project with the exact Mathlib dependency graph, its pinned
dependency checkout/cache, the existing regular `runtime.lock`, and native Lean
4.33.1. The runner does not install or repair any of these components.

The required compiler commit is
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`; Mathlib is pinned to
`0df444a360eaa60ab8c11dca51a86af692955474`. These pins come from the owner
repository's audited bootstrap source; its location and Git blob are recorded in
`verification_manifest.json`. A minimal Mathlib project or an existing larger
project can be used. Additional project dependencies are neither inspected nor
included in the compiler's import paths or dependency report. No formal-conjectures
checkout is required because the helper modules import only Mathlib and each other.

First validate the public bundle without accessing a runtime:

```bash
python3 verify_lean.py --validate-only
```

Then verify the existing environment without compiling proofs or creating an
evidence directory:

```bash
python3 verify_lean.py \
  --check-environment \
  --project /absolute/runtime/project \
  --runtime /absolute/runtime \
  --lean /absolute/native-toolchain/bin/lean
```

Finally run the helpers, using a **new** evidence directory outside both the
runtime and the source bundle:

```bash
python3 verify_lean.py \
  --project /absolute/runtime/project \
  --runtime /absolute/runtime \
  --lean /absolute/native-toolchain/bin/lean \
  --output /absolute/new-w07-evidence
```

Replace the placeholder paths with the device's known locations. The runner
requires the native compiler inside an existing toolchain, not an Elan shim.
It holds a nonblocking shared lock on the existing `runtime.lock`; it neither
creates that lock nor changes runtime files. The runtime owner is responsible
for using the same lock exclusively during setup or cache changes.

At authoring there was no verified execution connection to the user's device.
The command above is ready for that existing runtime, but providing it does not
record a device run. Device verification remains pending until its actual exit
status, hashes, compiler logs, and axiom reports are available.

The environment check requires the exact Mathlib/transitive dependency graph,
exact checked-out revisions, clean tracked dependency sources, and prebuilt core
and Mathlib root imports. Absent import directories for pinned tool dependencies
are recorded and omitted; direct Lean cannot fetch or build them. If an actually
required import is absent, compilation will stop and its diagnostic will be retained.
Such an infrastructure failure does not show that a mathematical statement is false.
Existing compiled imports are reused; the
runner does not rebuild them or independently attest their cache origin.

The verifier invokes the native Lean executable directly with explicit import
paths and a minimal environment. It never invokes Lake, a toolchain manager,
Git mutation, installation, cache restoration, network access, or upload.
Source files are copied into the new evidence directory before compilation.
Logs redact absolute paths; JSON records contain logical source/module names,
source hashes, pins, exit codes, and axiom lists, without environment contents.

## Evidence and exit codes

The evidence directory contains `verification.json`, sanitized `logs/*.log`,
public source copies, and isolated compiler outputs. To share a result, the JSON
and logs are sufficient; no compiled cache or runtime directory needs uploading.

| Exit | Meaning |
|---:|---|
| 0 | Bundle validation, environment inspection, or helper checks completed; read `status` to distinguish them. |
| 2 | Invalid invocation, source allowlist, manifest, or declaration inventory. |
| 10 | Pinned runtime is missing, incomplete, modified, or incompatible; no proof verdict. |
| 11 | A Lean source hash differs from the manifest. |
| 12 | A helper or root-qualified statement guard failed to compile. |
| 13 | A declaration uses an axiom outside `propext`, `Classical.choice`, `Quot.sound`. |
| 14 | Complete, recognizable axiom reports were not produced. |
| 70 | Local I/O or verification infrastructure failed. |
| 75 | Runtime lock is busy; verification deferred. |
| 124 | A bounded command timed out; partial compiler diagnostics are retained. |
| 130 | Verification was interrupted. |

The per-command timeout defaults to 300 seconds and can be set with `--timeout`
between 1 and 1800. The runner uses explicit conditions, not Python assertions,
for validation, so Python optimization cannot silently disable its checks.

## Sources inspected in the permitted repository

- [Exact target](https://github.com/tharunekam/open-math-agents/blob/main/statements/oeis-a086811.lean),
  statement blob `31c3f3fbfa261b0c95488b7a0810278c0473b284`.
- [Verification rules](https://github.com/tharunekam/open-math-agents/blob/main/VERIFY.md),
  blob `a488d2496a07c866aadc66609a106ba0b5c0c732`.
- [Pinned bootstrap](https://github.com/tharunekam/open-math-agents/blob/research/lean-hourly-20261129/research/hourly-lean/runtime/bootstrap_lean.sh),
  blob `ac14b08a36ee25d49401ac94c51da288388eadaa`.
- [Pinned official checker](https://github.com/tharunekam/open-math-agents/blob/997e250e2ff63427d0b364ed986f2ab40a5562c9/tools/check.sh),
  blob `0863c4994bab16c572c45e96c10ce850144e9a47`. The runner follows its
  root-qualified guard and fixed axiom policy, while remaining a separate helper
  verification utility.
