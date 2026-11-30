# Independent review of HostHistory guard repair

**Verdict: PASS for the exact two-edit repair; compiler rerun pending.**

The unchanged author source has SHA256 `1d2d8b8bd4a46bba0700479a36005a1439f2e8a9f63b50debf3e1170ab588817`. The repaired
guard has SHA256 `d2c468cd4535cbfd15b7d53aa7b9369e4743ec79661c729cfc4b5befd5de700c`; the unchanged declaration map has
SHA256 `b7f9aade977cd17bef509a6b18f3ee3311ba0b73b4b8d70252a735444f0bd8f8`. The prior guard is reconstructed exactly
with SHA256 `c140756ba9735aaccef9dc8b33f70b86395d2ff788046dcff769d7ba680fcd7a` and occurs byte-for-byte in the
actual run `46360777107` leaf-history guard artifact. The unchanged source
without its repeated import also occurs in the actual source artifact.

## Actual diagnostic and repair

The actual failures at assembled lines 500 and 530 are the union and
intersection literal guards. Their printed types look identical but their
finite-set operations carry different decision instances. The declaration
statement uses the supplied `[DecidableEq Destination]`; proof-local
`classical` changes which instance is synthesized for the theorem application.
The repair removes that command only from
`used_destinations_after_step_guard` and `restricted_card_increment_guard`.
`open scoped Classical` remains available for propositional decidability.

All five literal statement headers were compared against the exact prior
guard and are byte-identical. The source is entirely unchanged. No premise,
conclusion, auxiliary definition, or proof dependency is weakened. The
mathematical and applicability review in the earlier independent report
therefore remains valid. No additional source repair is requested.

## Verification limit

Pure source-policy validation and adapter assembly pass. The repaired
standalone assembly has SHA256 `2841762060ac233d07a743573d8bde051b952864932714bfe2db51a2a95ef40f` and contains ten
expected source/guard axiom requests. No compiler was invoked by the reviewer.
All five original HostHistory source reports in the failed combined module
already contain only allowed axioms, while the two failed guards contain
`sorryAx`. This does not establish acceptance of the repaired helper; the
actual rerun must accept both source and guard pairs.
