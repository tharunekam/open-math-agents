# A086811 helper verification: batch 2

The first hosted run compiled the original six parity declarations and six
explicit-type guards successfully under the pinned Lean 4.33.1 compiler.
The permitted-axiom audit passed. The separate cyclotomic coefficient source
was rejected because an antidiagonal membership name selected the wrong API.
Its full compiler log and generated axiom reports are preserved in
../../../kernel-evidence/batch1; a recovery term from that failed source
is not counted as a proof.

This source batch contains exactly one API-reference correction to that
coefficient module, with its statements and eight guards unchanged. It also
contains a new divisor-partition module and ten guards. Independent reviews
cover the correction, concrete partition, integer weights, and guard types.
These eighteen pairs still require real compiler evidence.

The original successful parity source is reused rather than submitted for
another isolated check. A separate request-only commit will pin these new
sources by immutable commit, Git blob, and SHA-256.

The mathematical scope is reusable support for the known integrality route.
It does not establish the complete A086811 conjecture, nonnegativity, an
official catalogue verdict, or novel mathematics. All project writes are in
tharunekam/open-math-agents under the w10 lease; w07 retains target ownership.
