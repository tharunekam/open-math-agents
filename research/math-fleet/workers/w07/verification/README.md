# A086811: finite partition parity and the n = 3 endpoint

This isolated candidate adds the finite coefficient expansion and the actual
partition-dependent divisor involution to the preceding even-index bundle.
It also supplies a symbolic proof that the exact catalogue expression is `6`
at `n = 3`, for every prime `q > 3`.

The new unconditional result concerns the finite Euler coefficient model:
for every `n >= 5`, its sum over the actual odd-weight divisors of
`n * primorial n` is even. The final exact-formula theorem **still assumes**
that the cyclotomic coefficient pair equals that finite model. Proving this
identity remains necessary for integrality at arbitrary odd indices. General
nonnegativity remains a separate unresolved requirement.

## Verification status

The bundle has **22 Lean source modules and 154 named declarations**. The fixed
source inventory and all hashes pass `--validate-only`; that check does not
run Lean. Each new declaration and every imported research declaration must
pass the native compiler, root-qualified guards, and the generated axiom audit
before this expanded bundle can receive a successful verification verdict.

All 17 preceding even-stage source files are copied byte-identically from
commit `e4a884b2acd629840d40532801c87c9a497bd891`, even-stage manifest
`24379472803db0b6fb1e3318a855fa241b1912128c87e6c294ef58da44f59635`.
That repaired stage subsequently passed all 18 compiler checks and the complete
114-declaration axiom audit in
[run 46357410448](https://github.com/tharunekam/open-math-agents/actions/runs/46357410448).
Its literal all-even-index integrality theorem is therefore kernel checked.

The original 33 declarations passed the native compiler and axiom audit in
[run 46353480310](https://github.com/tharunekam/open-math-agents/actions/runs/46353480310).
The 52-declaration extension passed in
[run 46355178180](https://github.com/tharunekam/open-math-agents/actions/runs/46355178180).
Source reuse and those prior results do not replace the new assembled check.

## What the new modules prove

| Module | Named declarations | Exact scope |
|---|---:|---|
| The 17 preceding modules | 114 | Checked exact normalization, all-even integrality, and supporting polynomial, divisor, partition, and prime-selection results. |
| `FinitePartitionExpansion` | 15 | Expands a finite polynomial product using multiplicity vectors for parts `1,...,n`, then removes zero multiplicities from each product. |
| `PrimeSupportToggle` | 14 | Constructs the actual divisor involution for each partition support and proves its symmetrized contribution has even sum on the odd-weight slice. |
| `EulerPartitionParity` | 3 | Combines those two arguments; states the remaining cyclotomic identity explicitly in a conditional exact-formula theorem. |
| `SmallIndexThree` | 8 | Computes the six divisor coefficient pairs symbolically and proves `b(3,q)=6`, integrality, and nonnegativity at this endpoint. |
| `PartitionGuards` | 0 named declarations | Checks the precise finite-model interfaces, the explicit bridge assumption, and the literal catalogue formula at `n=3`. |

The support prime divides none of the original supported part sizes. Its
existence follows from the already specified prime-factor-sum bound and the
sum of odd primes up to `n`. No gcd or common-valuation assumption is needed.
Divisors containing the square of this prime contribute zero. On the remaining
divisors, multiplication or division by the prime forms a closed involution,
preserves odd quotient weight, has no fixed points, and reverses every relevant
Möbius exponent. The prime may depend on the partition.

The finite expansion handles `n=0` consistently as an empty product, although
the actual support-prime theorem requires `n>=5`. Multiplicities range from
`0` through `n` inclusively, and the partition filter requires weighted degree
exactly `n`.

## Exact remaining bridge

For the actual `n,q,d`, define

\[
\nu_d(j)=\begin{cases}\mu(d/j),&j\mid d,\\0,&j\nmid d.\end{cases}
\]

Let `E_n(ν)` be the finite polynomial product defined in
`FinitePartitionExpansion.lean`. The missing equality is

\[
[X^n]\Phi_d+[X^n]\Phi_{dq}
= [X^n]\bigl(E_n(\nu_d)+E_n(-\nu_d)\bigr)
\]

on the odd-weight divisor slice, for the catalogue hypotheses. The conditional
theorem and its guard show this assumption in full. The normalized `d=1`
cyclotomic factor must be treated correctly when establishing it. The small
odd endpoint is now separate, so a successful bridge for `n>=5`, together with
the preceding even-index theorem and `SmallIndexThree`, would cover the
integrality conjunct. None of these parity statements proves general sign.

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
  --output /absolute/new-w07-partition-evidence
```

The runner never installs, downloads, invokes Lake, modifies Git/runtime
sources, prints environment contents, or uploads results. The runtime owner
provides the existing `runtime.lock`; verification takes a shared nonblocking
lock. The output directory must be new and outside both runtime and bundle.
No verified execution connection to the user's device has been observed;
providing this command is not evidence of a device run.

`python3 verify_lean.py --validate-only` needs no runtime. The separate
`--check-environment` mode checks the exact native compiler and public dependency
graph without compiling proof sources. Additional dependencies of a larger
existing project are excluded from the import path and report.

## Inventory and audit

The only new declaration-form allowance is the exact audited abbreviation
`OMA.Research.A086811.MultiplicityVector` in `FinitePartitionExpansion`.
The fixed namespace, section, filename, and import lists cover these 22 modules.
All previously reviewed runtime, locking, path, compiler, privacy, timeout,
and axiom checks remain unchanged. `PartitionGuards` imports the preceding
guards, and the generated audit prints axioms for all 154 named declarations.
Only `propext`, `Classical.choice`, and `Quot.sound` are accepted.

The authoritative output is `verification.json` together with sanitized
`logs/*.log`. Only `status: kernel_checked_helpers`, all module exits zero,
and all 154 complete acceptable axiom reports constitute a successful check
of this exact bundle. This remains a scoped research result, not an official
complete-target checker verdict.
