# Run-4 dependency repair: allowed incidence and local-host pool

**PASS for exact dependency rebinding. Both new families remain uncompiled.**

The independently reviewed token repair changes its source to `262118ffcdb4414e9eb4628738221decd052f0785e527339176e687642dba3c1`; the residual repair changes its source to `bac57b0570e03caf95cb8030c6812509f167ac6b7381430709bb27ebec231137`. Both narrow repair reviews remain separate and preserve the failed run-4 evidence.

The allowed-incidence source is now `42168fd8532361395a0069e57d26bfee3a3b0e2b362c26ae30f9dd127f188a0b`. It equals the exact repaired token prefix, the same two separators, and the unchanged allowed-incidence append. Its six literal guards and declaration map are unchanged.

The direct H2 local-host source is now `4043bc1e2c9a79d8426a0e04605ff0dda27e5bbe07501be271847e57a5e3772e`. It equals the exact repaired residual bundle, the repaired allowed-incidence bundle with only its leading duplicate import removed, and the unchanged wrapper append, with the documented separators. Its public statement, guard and declaration map are unchanged.

I reconstructed both old and new sources byte for byte and verified every new append, guard and map against the preceding independent mathematical reviews. Their mathematical findings continue to apply. Pure source-policy and audit assembly pass for each new intake; exact assembled hashes are in the JSON report. The unchanged guards are normalized only by deleting their standalone axiom-print commands.

This addendum binds the existing source reviews to the repaired dependency bytes. It does not confer kernel acceptance. No compiler, new test suite, author-file edit or remote mutation was performed.
