# Offline source-composition audit

An intermediate target can already follow from integrated reductions even when
`proofs/<target>.lean` is absent. `source_closure.py` checks a pinned packet of
source files and emits the exact reduction chain supporting that finding.

This is a conservative **source review**, separate from the Lean checker and the
coordinator. It neither authorizes development nor changes any repository,
lease, claim, proof record, or official verdict. It has no network dependency.

## Run the recorded real example

From the repository root:

```sh
python3 -I research/math-fleet/tools/source_closure.py \
  research/math-fleet/reviews/controller-20261130/erdos827/h2-composition/CLOSURE_INPUT.json
python3 -I research/math-fleet/tests/test_source_closure.py
```

The example records source commit
`5f6ad4f06bff89441b747a758069a716ffaac40e`. Its four leaf files and two reductions
produce a six-node certificate for
`Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2`. The separately preserved
`SOURCE_PINS.json` records the original retrieval evidence, including identical
source bytes at PR16's base. No new Lean invocation is performed by this audit.

## Input contract

The JSON object contains `schema_version: 1`, the authorized `repository`, an
immutable forty-character `source_commit`, the exact intermediate `target_id`,
and a nonempty `files` array. Each file has:

| Field | Meaning |
|---|---|
| `repository_path` | Exact `proofs/<step>.lean` or `reductions/<step>.R<n>.lean` path |
| `local_file` | Relative source path within the manifest's directory |
| `git_blob` | Git blob SHA1 of the exact fetched bytes |
| `sha256` | SHA256 of the same bytes |

Retrieve each source from the named commit and record its actual blob identity
before creating the manifest. The script verifies local bytes against both
hashes. It cannot independently prove that the supplied commit contains them.
Changing a source and its hashes does not create an authentic GitHub observation.

Only literal intermediate interfaces are supported: an unparameterized
`theorem OMA.solution : OMA.R_...Hk := ...`, and a reduction namespace with
contiguous `def H1 : Prop` through `H2`, `H3`, or `H4`, followed by
`theorem main : H1 → ... → Hk → OMA.R_...Hj := ...`. The actual namespace uses
the repository's existing sanitization convention; each final `Hk` is separated
from it by a dot. The expected parent-reduction import must be present.

The reader tracks ordinary namespace and section commands and masks nested
comments and ordinary strings. It rejects unsupported target contexts,
missing or duplicate declarations, extra arguments, mismatched hypotheses,
ambiguous sanitized identifiers, malformed scopes, and forbidden proof escapes.
It deliberately refuses unsupported grammar instead of interpreting it as a
successful audit. This narrow reader does not replace Lean elaboration,
statement guards, or the imported-axiom audit.

## Closure and output

Every checked direct-source interface is a seed. A reduction can establish its
parent only after **all** its hypothesis nodes are established. If a target has
several reductions, **one complete reduction** suffices. The program repeats
this rule to its least fixed point; a cycle without a proved entry cannot
bootstrap a result. Reduction IDs determine a reproducible choice when several
complete alternatives are available in the same round.

The certificate lists only the selected proof chain, including repository paths,
children, and derivation rounds. The report also preserves every input file's
verified hash and lists unresolved nodes from the supplied packet.

| Exit | `status` | Interpretation |
|---|---|---|
| 0 | `source_closure_established` | The supplied literal source interfaces compose to this target. |
| 3 | `source_closure_not_established` | This packet did not establish closure. This does not show the target is open. |
| 2 | `invalid_input` | A required identity, interface, path, or supported-input condition failed. |

Every report explicitly sets `new_kernel_check_performed`,
`official_acceptance_claimed`, and `admission_authorized` to `false`.
Use `--output report.json` to save the machine-readable result.

## Use during target intake

First refresh main and the full relevant reduction graph. For a suspected
compositional duplicate, collect an authentic pinned packet and reproduce its
certificate. Exclude the duplicate only after reviewing that evidence and the
integrated sources' provenance. An incomplete packet cannot certify eligibility.

Before any new proof development, independently finish the existing admission
checks: direct solutions and refutations, all alternative reductions, competing
exact-file PRs, current source revisions, and live worker/target ownership.
The existing coordinator and official checker remain authoritative for their
respective gates. This utility is an additional reproducible review aid.
