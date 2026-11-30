# Independent review: frozen-test history, revision 2

**PASS for the ordinary mathematics, fully expanded guards, minimal instance-preserving guard repair, and exact source binding. The four new statements remain uncompiled.**

The reviewed source is `FrozenTestHistory.lean`, SHA-256 `79c6c34b347fc27795f32ed18d035457afb5dc22922a0551e3fcf64c93b1cedd`; append `c4e35cf91c44e4788ce5c056f97998414c4b43833a5cdba25c31a571d915a3bf`; revised guard `82c98191ba954a8dec3ed81e17ca1d5eeaad177095bdd9798c33d959cc793a1d`; declaration map `6adfbfda73561c2e325e698ea56ca41913db20ed5dcccee5650ba16e8da18414`.

## Mathematical audit

A test at v sees precisely the partial assignments at hosts strictly below v. If u is not below v, any visible token has a host different from u, so updating u leaves the restricted history unchanged. This includes the boundary u = v. If u < v, restriction commutes with assignment at u; arbitrary choice values at other hosts remain masked by assignHost.

The row identity retains both necessary history hypotheses. The current host is unassigned in old, preventing the update from deleting an old destination. Freshness against old implies freshness against restricted old. The used and chosen destination sets are therefore disjoint within each guest, so intersection with the fixed test set has exactly additive cardinality when u < v. The increment is zero otherwise.

The column identity uses the same disjoint union to add membership indicators separately for each guest. Multiplication by a fixed real weight and summation preserves equality, even for negative weights. No positivity premise is needed for this identity. The weight and any eligibility mask must be fixed across the identity. The statement does not itself prove nonnegative or bounded increments needed later by the potential argument.

These are identities for sets of distinct destinations. They do not silently replace sets by token multiplicities or assume current choices are injective; any later token-count conversion needs its own injectivity premise. No complete schedule is assumed.

## Guard repair and binding

All four guards expand the restriction and every used/chosen/assignment definition literally and retain every source hypothesis. Revision 2 removes only the proof-local `classical` commands from the row and column guard applications. Re-inserting precisely those two lines reconstructs the previous guard hash `6f2c20c84343559390e21ffccb21bea1c60e91655888fb318f46105ca86d98cf`. No type, source proof, declaration, or theorem application changed. This preserves the supplied destination equality instance, following the concrete hidden-instance mismatch exposed in the batch3 base guards.

The 7,676-byte HostHistory prefix, SHA-256 `1d2d8b8bd4a46bba0700479a36005a1439f2e8a9f63b50debf3e1170ab588817`, is unchanged. The complete source equals that prefix, one newline, and the exact append. All frozen files and the pure adapter assembly match; the expected assembled SHA-256 is `d0b942ae7bcb82734142a576bfa3099b5c75f00abba42c3bfb02fd15f385176f`, with eight requested source/guard reports.

The base prefix participated in the rejected batch3 leaf-history module. Its clean subsidiary source reports do not assign module-level acceptance to this new packet. This review performs no compiler run and proves no full schedule, embedding reconstruction, or original H2 target. Only the selected session project was accessed.
