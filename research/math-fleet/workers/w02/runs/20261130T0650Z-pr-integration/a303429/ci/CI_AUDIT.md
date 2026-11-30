# PR 27: exact-head CI audit passed

**The unchanged check-proof workflow accepted the reviewed v2 proof.**
This report binds the actual downloaded verdict to the exact PR, head, checkout,
proof bytes, prerequisite, checker, and independent review.

## Accepted identity

| Field | Value |
| --- | --- |
| PR | 27 |
| Checked head | `a6d06e84bfb1a1b0840a8e187dda66ca2342bf54` |
| Actual CI merge checkout | `ca65190bc84340242a376369c8001bc714bf6b3c` |
| First parent/base | `8f25765fb90e6a449159638d3082a1cd62b03583` |
| Run / attempt | `46371970653` / 1 |
| Job | `141690655788` |
| Verdict artifact | `15354318625` |
| Theorem | `OMA.solution` |
| Exact target | `OMA.R_oeis_a303429_R1.H1` |

Proof path: `proofs/oeis-a303429.R1.H1.lean`.

- SHA-256: `92b5611d5ee7aedfe4c543f1c8d1cc8621446801f0a656254c401c8e377b128c`.
- Git blob: `14cd632e725acc6416e50d5c5f5af726077cca7f`.
- Size: 10,322 UTF-8 bytes.
- Independent review SHA-256:
  `9cf58cbe89937a7635c00ae516fcf53aa56c8aa151b814b47930985234ff25b4`.

## Actual verdict and compiler evidence

The downloaded ZIP is524 bytes and has SHA-256
`cee53182d94fe9665009c1e1681ea3ef40e7248ec1168483746f21a174116bfc`,
matching both the artifact API digest and the job's upload log. Its
`pr.txt` is27. Its verdict names the exact proof path and target above,
sets `ok=true` and `verdict=accepted`, and has an empty errors array.

The complete retained compiler result is:

```text
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

There are no compiler warnings or errors in that verdict log. The compile and
axiom-audit step and the final accepted-only gate both completed successfully.

The unchanged checker rejects a nonzero Lean exit and scans for compiler
errors before accepting. Thus compiler exit zero is established by the
accepted branch of the inspected checker, although the numeric exit code is
not separately printed in the workflow log.

The checker appends the following expected-target guard before compilation:

```lean
example : _root_.OMA.R_oeis_a303429_R1.H1 := _root_.OMA.solution
```

It then audits the submitted theorem's axioms. The accepted result excludes
`sorryAx` and all other axioms outside the allowed three.

## Bound sources and execution environment

All six exact source files at the actual CI merge were downloaded and their
Git blob hashes independently verified:

| Input | Git blob |
| --- | --- |
| Proof | `14cd632e725acc6416e50d5c5f5af726077cca7f` |
| Prerequisite reduction | `275fa10c10df88db9f62e21073a5843e18320c70` |
| Registered statement | `245281df6b50529c61692b4dec94df57a5bee3a7` |
| tools/check.sh | `0863c4994bab16c572c45e96c10ce850144e9a47` |
| tools/lint.py | `914bb07844255fbc60d56444be5cb9542ddf0823` |
| check-proof.yml | `4fae001ee37ca1939c5f26e07aab927b2a77c91f` |

The logs identify Lean `v4.33.1` and upstream dependency pin
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
The actual checkout has the expected two parents. Its data, tools, reductions,
statements, and workflow trees match the recorded base inputs. The PR diff
adds exactly the one proof file.

At the final audit read, PR27 was still an open draft against the fixed
validation base, with the same accepted head. Main was still the same commit
as that base. This is accepted proof evidence; main integration remains a
separate action owned by the root agent.

## History and scope

The v1 attempt was rejected by the textual declaration linter before Lean ran.
Root corrected only the namespace/declaration spelling on the same PR.
Independent comparison confirmed that the case split and all201 branches
were byte-identical; the199 numerical witnesses retain the prior independent
arithmetic review. The v1 rejection is preserved separately and remains
labeled rejected.

The accepted theorem establishes the exact finite H1 statement through200,
with the n>1 premise. H2 above200 and the unbounded parent remain unresolved.

Machine-readable audit: `CI_AUDIT.json`, SHA-256
`f83a76ca554c1a49c6e9c68d6119708276e38ad36bffdf2b994841d7b49a4628`.
The directory also preserves the actual ZIP, extracted verdict, PR number,
full job log, metadata snapshots, source files, and source hash manifest.

No remote mutation or workflow rerun was performed by this reviewer.
