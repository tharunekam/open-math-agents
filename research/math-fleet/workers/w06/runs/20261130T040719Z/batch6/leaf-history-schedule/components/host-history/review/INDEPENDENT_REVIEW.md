# Independent review: HostHistory extensional guard repair

**Verdict: PASS. Repaired guards remain UNCOMPILED pending an actual rerun.**

The exact unchanged source is `1d2d8b8bd4a46bba0700479a36005a1439f2e8a9f63b50debf3e1170ab588817`. The repaired guard is
`6017e0bbb080d2603f9d02ec5224fb735837d37cadb52f27edf615d82038f678` and the unchanged declaration map is
`b7f9aade977cd17bef509a6b18f3ee3311ba0b73b4b8d70252a735444f0bd8f8`. The previous guard, recovered byte-for-byte
from the actual run `46363804420` leaf-history artifact, is
`d2c468cd4535cbfd15b7d53aa7b9369e4743ec79661c729cfc4b5befd5de700c`.

## Diagnostic-grounded proof changes

The original failures at assembled lines 499 and 528 are the union and
intersection-cardinality guard transports. Removing local classical commands
had not established the necessary equalities across decision instances.

The new proofs first establish the assignment function's literal form by
function extensionality and a case split on the host equality. The union
guard then transports the original source equality through finite-set
membership: `Finset.ext_iff`, `mem_filter`, and `mem_union` expose the same
logical membership condition on both sides. The cardinality guard establishes
the used/chosen intersection equalities extensionally, takes their cardinals
with `congrArg Finset.card`, and composes them with the original source
cardinality theorem. These operations are valid independently of which
decision instances the expressions contain.

All five literal statement headers were compared exactly against the actual
prior guard and are byte-identical. Only the two reported proof bodies
changed; the other three proof bodies and the entire author source are
unchanged. Unassigned-host and same-guest freshness premises remain intact.
No definite source/API defect remains from this inspection, and no additional
fix is requested.

## Binding and verification limit

Pure adapter validation and assembly pass. The exact assembled hash is
`5df20149d04b2828c08ecf3c0707831ea02d9810e6a54fa990974b6bfdac2a6a`, matching the author's repair manifest; ten
source/guard axiom reports are expected. All five original source reports in
the failed module already contain only allowed axioms, but the repaired
paired guards still require the actual compiler rerun. No compiler or remote
action was performed by this reviewer.
