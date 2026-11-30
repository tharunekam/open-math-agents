# All-index publication scope review

**Verdict: pass for the exact reviewed payload; no blocking finding.**

The review covers the frozen 80-file payload with SHA-256
`aec4477b93108214f9ec474af8c80ec3fee2a76cd3a76b2ec6e16f0c0dce0d86`,
containing 474,750 content bytes. Its intended destination is
`research/math-fleet/w10` in **tharunekam/open-math-agents**, based on
`9ce33c73cbe0b4175331ca7e02b642dc1fcd199f`. The machine-readable report records every
reviewed destination and content hash.

## Destination and state boundaries

Every payload path is under the stated w10 run directory, except the one intended
w10 `STATE.json` update. There are no CONTROL, w07 source, workflow, or helper-verifier
request changes. This review does not authorize an unreviewed change outside those
paths.

I fetched the prior state at the exact parent commit and compared its parsed values
with the outgoing state. The complete delta consists of `status`, `updated_at`,
`next_action`, and the two evidence additions `owner_all_index_integrality` and
`cross_order_sign_reduction`. All other state values, including active-run,
lease-handoff, ownership, branch, and previous-run fields, are unchanged. Historical
state entries have not been misclassified as new cross-repository actions.

## Disclosure and source lineage

The new content and the precise state additions contain no identified private
workspace or conversation identifiers, signed download locators, credential-shaped
values, proprietary material, or unrelated project source. All GitHub repository
links in new content point to `tharunekam/open-math-agents`. The other linked hosts
are the public OEIS source and DOI attribution. Public Lean/Mathlib dependency
identities are distinguished from project source.

I decoded the preserved base64 artifact. Its ZIP has no archive comments, member
comments, or extra fields. Its 33 expected members have no path escapes or symlinks,
and every member is byte-identical to the corresponding outgoing unpacked evidence.
The native logs, metadata, source inventories, and mathematical reviews were
inspected within their stated source and result boundaries. This is a bounded
payload and lineage review, not an audit of every historical repository byte or a
universal guarantee that no secret exists elsewhere.

## Native evidence and statement coverage

I independently fetched the successful public [run 46362039687](https://github.com/tharunekam/open-math-agents/actions/runs/46362039687),
its artifact metadata, and the immutable [literal guard](https://github.com/tharunekam/open-math-agents/blob/154cc07acfd97da6c42f3e215ccd9e7ce88f49b7/research/math-fleet/workers/w07/verification/AllIndexGuards.lean).
The run is bound to source commit `154cc07acfd97da6c42f3e215ccd9e7ce88f49b7` in the
selected fork. Artifact `15351011595` has 16,602 bytes and SHA-256
`96c187bdee6e07a2f4124d62f91e10947045cb02be9b8b49ef8aaddf68536276`; those values match
the decoded outgoing archive and saved metadata.

The independent payload checks confirm all 28 source hashes and Git blobs, all 29
exit-zero compile checks, and exactly 198 unique raw axiom reports. The expected
inventory, manifest, raw log, and verification JSON agree. Every reported axiom is
in `{propext, Classical.choice, Quot.sound}`. The final theorem, its `n >= 5`
companion, and the actual coefficient bridge each use exactly those three. The
runtime identities and the two separately preserved copies of the final verification
and axiom evidence also agree.

The published guard is byte-identical to the same-commit public source. It states
the rational catalogue formula explicitly and applies the root-qualified all-index
theorem with only `2 <= n`, `q.Prime`, and `n < q`. It retains no even-index,
coefficient-identity, or parity premise. The public catalogue reference is clearly
identified as the original unresolved conjunction; its placeholder is not imported
into the successful compiled bundle.

I inspected the offline `verify_archive.py` consumer. Its fixed module/axiom checks,
archive validation, source identities, and manifest/report relationships match the
actual frozen inputs. It is an evidence consistency consumer, not an additional
Lean proof run or an independent rebuild of the cached dependencies.

## Claims and frozen packet identities

Both embedded publication manifests match every listed outgoing file exactly. The
older 154-stage review is preserved as the earlier conditional result. Its 154
reported targets are a subset of the final 198, with 44 additional unique targets;
these counts are not additive solved-problem totals. The reports explicitly retain
that distinction and also acknowledge overlap with earlier w10 work.

The all-index integrality claim is supported by the successful actual modular run.
The historical standalone prototype is explicitly known-failing and unexecuted;
its retained guard and provenance are not presented as another compilation or a
queued request. The sign barriers remain qualified as obstructions to proposed
sufficient arguments, not counterexamples to the complete average.

The publication consistently leaves general nonnegativity and complete catalogue
acceptance unresolved. It makes no novelty or clean-dependency-rebuild claim. No
source repair, GitHub write, CONTROL update, CI rerun, or frozen-payload modification
was performed by this scope review.
