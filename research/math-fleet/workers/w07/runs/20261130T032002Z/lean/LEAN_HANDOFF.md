# A086811 Lean feasibility and scoped helper handoff

Recorded: 2026-11-30 UTC. Stage: **research**. The Lean file has not been elaborated,
kernel checked, officially checked, committed, or submitted by this subtask.

## Artifact

`ParityPairing.lean` is a 128-line, self-contained `import Mathlib` draft containing
six generic theorems, with no proof placeholders:

1. `reciprocal_pair_sum_eq`: in a commutative semiring, `P*Q=1`, `P*U=1`,
   `Q*V=1` imply `P+U=Q+V`.
2. `two_dvd_finset_sum`: a finite sum of even integers is even.
3. `two_dvd_weighted_pair`: if `2 | w₁+w₂` and `2 | c₂-c₁`, then
   `2 | w₁*c₁+w₂*c₂`.
4. `two_dvd_paired_sum`: a sum over a set of representatives and its disjoint
   injective image is even when each paired contribution is even.
5. `two_dvd_weighted_sum_of_pairing`: the full weighted finite-sum version,
   allowing an unpaired remainder with even weights.
6. `exists_int_of_two_mul_eq_even`: if `2*b=N` in the rationals and the integer
   `N` is even, then `b` is an integer.

SHA-256:

`d3b204b9b6fe8c2dc2cc8b9c8ccea470d82c4c7bae80817f85807fbdce956442`

A static scan found no occurrence of the tokens `sorry`, `admit`, `axiom`,
`native_decide`, or `unsafe` in the Lean source. This scan is not a Lean verdict.
The proof uses ordinary finite-sum identities, `ring`, `push_cast`, and `linarith`.
Exact API elaboration, import sufficiency, and axiom audit remain unchecked.

The artifact is a conditional algebraic helper. It does not prove a cyclotomic
coefficient identity, construct the divisor partition, prove integrality of the
A086811 value, or address its nonnegativity.

## Runtime evidence

Python `shutil.which` and the shell command `command -v` found no `lean`, `lake`,
or `elan` on PATH. They found `/usr/local/bin/git`, `/usr/bin/gh`, and
`/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3`.

The accessible directory `/opt/codex/runtimes` contained only
`codex-primary-runtime`. An `rg --files --hidden --no-ignore` search of the
approved runtime, executable, and skill roots returned no file named `lean`,
`lake`, `elan`, `Init.olean`, `Mathlib.olean`, `lean-toolchain`,
`lake-manifest.json`, or `lakefile.lean`. `/root/.codex/skills` did not exist.
This establishes lack of a discoverable ready Lean runtime in the inspected
approved locations, not a claim about inaccessible locations.

At the disk-space observation, the workspace filesystem had:

- Total: 20,957,446,144 bytes.
- Free: 592,977,920 bytes (about 565.5 MiB).

The operating protocol describes the restored Lean/Mathlib runtime as roughly
15 GB. Bootstrap was therefore not attempted. No installation, download,
escalation request, network workaround, or interaction with w10's verification
branch/workflows occurred.

The owner-repository bootstrap source fetch returned a GitHub 429 queue timeout;
that failed path was not retried. It is not evidence of a compiler verdict.

Protocol pins, read from the owner-repository operating protocol:

- Lean: `4.33.1`.
- Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`.
- formal-conjectures: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- checker: `997e250e2ff63427d0b364ed986f2ab40a5562c9`.

The next compiler action is for the runtime owner to run `lake env lean` on
these exact bytes from the pinned, already-built project, under the protocol's
shared runtime lock, then record a fully qualified theorem guard and axiom
audit. This subtask neither requested nor dispatched a workflow.

## Smallest useful remaining bridge

For even `n >= 4`, write `M = n * primorial n`. For each divisor `d` define

`w d = (M / d : Nat)` cast to `Int`, and

`c d = coeff n (cyclotomic d Int) + coeff n (cyclotomic (d*q) Int)`.

The exact finite-sum endpoint needed from the existing target is

`2 * b n q = (sum d in M.divisors, w d * c d : Int)` cast to `Rat`.

This normalization requires cyclotomic base change from `Int` to `Rat`,
positivity of `M`, positivity and exact division for its divisors, and finite-sum
distribution. Once the integer sum is even, the final helper extracts the
integer witness for `b`.

The proposed divisor partition chooses a prime `ell` with `n/2 < ell <= n`:

- `rest`: divisors `d` for which `M/d` is even.
- `reps`: divisors `d` for which `M/d` is odd and `ell` does not divide `d`.
- Pair map: `tau d = ell*d`.

Bertrand's prime is odd and cannot divide the even integer `n`; its exponent
in `M` is therefore exactly one. This yields the injective, disjoint paired
partition and odd paired weights. Those number-theoretic Finset facts are not
proved in the draft.

### Support simplification: no 2-adic valuation is needed

For every odd-weight divisor, `4 | M` and odd `M/d` imply `4 | d`. Write
`d = 2*m` with `2 | m`. The prime-dividing-index cyclotomic expansion identity
then gives `Phi_d(X) = Phi_m(X^2)`, so the linear coefficient of `Phi_d` is zero.

That is sufficient: because `n < 2*ell`, every nonconstant term of
`Phi_d(X^ell)` has degree greater than `n`. The stronger expansion by
`2^(v_2(n))` in the earlier notes is unnecessary. The independent mathematical
reviewer `/root/cyclotomic_integrality` confirmed this simplification in this run;
this is an informal review, not a Lean check of the source file.

In the ring `Z[X]/(X^(n+1))`, put

- `P = Phi_d`,
- `Q = Phi_(d*ell)`,
- `U = Phi_(d*q)`,
- `V = Phi_(d*ell*q)`.

The prime expansion identities and constant-term facts should prove
`P*Q=1`, `P*U=1`, and `Q*V=1` there. `reciprocal_pair_sum_eq` then supplies
`P+U=Q+V`. Extracting coefficient `n` gives exact equality of the paired
integer coefficients, a stronger statement than the parity hypothesis needed
by `two_dvd_weighted_sum_of_pairing`.

The most focused next Lean module should prove the following support statement
and the corresponding quotient equality, before adding the divisor arithmetic:

> If an integer polynomial `P` has constant coefficient one and linear
> coefficient zero, and `n < 2*p` with `p > 0`, then every coefficient of
> `P(X^p)-1` in degrees at most `n` is zero.

The version for `p=q>n` only needs the constant coefficient. An alternative is
to work directly with equality of coefficients through degree `n`, proving
truncated product compatibility and cancellation, rather than use an actual
polynomial quotient. The exact pinned Mathlib APIs for these two approaches
have not been checked in this environment.

The target also needs `n=2`, all odd indices, and nonnegativity for every
admissible `n,q`. The other mathematical reviewer owns the odd-index review.
Neither the draft nor the even-index argument resolves the full conjunction.

## Owner-repository sources read

- [Exact target](https://github.com/tharunekam/open-math-agents/blob/main/statements/oeis-a086811.lean),
  blob `31c3f3fbfa261b0c95488b7a0810278c0473b284`.
- [w07 research record](https://github.com/tharunekam/open-math-agents/blob/research/math-fleet/w07/research/math-fleet/workers/w07/runs/20261129T225526Z/RESEARCH.md),
  blob `af6d8b757ff99c2c7a04dd48172a103296c79a6b`.
- [Operating protocol](https://github.com/tharunekam/open-math-agents/blob/research/math-fleet-control/research/math-fleet/docs/OPERATING_PROTOCOL.md),
  blob `bcf87a44e84cc8084eb15792c43499d4d09e7bde`.

Only `tharunekam/open-math-agents` was read remotely. All local writes by this
subtask are confined to `w07_work/lean/`.
