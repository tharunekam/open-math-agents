# Independent actual hosted codec review

**PASS.** [Run 46420831809](https://github.com/tharunekam/open-math-agents/actions/runs/46420831809), job `141855259409`, ran at the exact deployed host commit `deddbfab61227a2943487bcb6a3da6cae2f75499`. It completed successfully at 12:40:19 UTC on 2026-11-30. All three job steps succeeded.

## Actual results

The actual job log records the unchanged original Python suite running ten tests with `OK`, and the finite-codec reader suite passing all 72 tests. All five fetched runtime source identities match the independently reviewed deployment. The hosted interoperability record reports `planned`, `changed: true`, `freshness_verified: true` and `remote_write_performed: false`.

The exact receipt SHA256 is `c42bc75451668115f4e12183821c15d8719318fcc41c8ece8614c5a67b7dca75`. I decoded its complete framed contents using the hash-verified codec and unchanged reader, checked the expected immutable request and original-Python source identities, and independently reran the pure proposal verifier against the recorded snapshot. Both original Python exit codes, `plan` and `verify-proposal`, are strict integer zero. Independent verification returned `valid_for_snapshot: true`, `remote_write_performed: false`, and `requires_remote_cas_and_readback: true`.

Freshness was checked using the actual interoperability log timestamp, not an assertion that this historical receipt is still fresh now. The original completion-head check recorded that the snapshot remained current during planning. The proposal is a target-null w03 heartbeat.

## Scope and evidence handling

This establishes actual hosted interoperability of the unchanged Python coordinator with the reviewed finite-float codec. It does not apply a heartbeat or change CONTROL. Any later adoption still needs a current snapshot fence, external nonforced CAS and exact readback.

The decoded UTF-8 job log is 920480 bytes with SHA256 `6fb6d70c11b7591d452d394c0e4b02fee4929aa7205cf96f5de178a010b18d5c`. Because it contains full CONTROL frames, the log and decoded registry were retained only in private tool memory. This publication-safe packet contains hashes, curated metadata and results; it contains no CONTROL body or framed receipt text. No hosted rerun, dispatch or remote mutation was performed by this reviewer.

