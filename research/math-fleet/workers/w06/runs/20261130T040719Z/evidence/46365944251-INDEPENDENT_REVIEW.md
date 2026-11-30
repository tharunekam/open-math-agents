# Fifth hosted run: independent artifact audit

**The evidence audit passes. The run remains REJECTED overall. Four frozen-test declarations are kernel-checked; all other twenty-six requested declarations receive zero acceptance credit.**

Run `46365944251`, attempt 1, used workflow commit `00c5d8e281ce514fd1ed6aa80e6a79166c5acb26` and input commit `f9bd72fc3f4b6451dff6e41180743a5fb0b58d2c` in `tharunekam/open-math-agents`. GitHub reports `completed / failure`. Artifact `15352059093` has ZIP SHA256 `1af5c16855cc223a2b47770747995d05fd830de78f03f167d1e20b0e58e22ca5`, matching its independently fetched GitHub digest.

| Helper | Compiler result | Source declarations accepted | Accepted paired reports | Compiler errors |
| --- | --- | ---: | ---: | ---: |
| leaf-history-schedule | Rejected, exit 1 | 0 of 15 | 0 | 1 |
| frozen-tests | Kernel-checked, exit 0 | 4 of 4 | 8 | 0 |
| h2-local-pool | Rejected, exit 1 | 0 of 8 | 0 | 10 |
| h2-test-budget | Rejected, exit 1 | 0 of 3 | 0 | 2 |

## Accepted result

All four frozen-test source declarations and their four exact expanded guards have actual clean axiom reports, matching `axioms.json` and the structured result. They use only `propext`, `Classical.choice` and `Quot.sound`; compilation exits zero with no timeout, error or recovery axiom. The accepted statements cover restriction after the freezing threshold, restriction commuting with an earlier assignment, the exact frozen row-cardinality increment, and the exact frozen weighted-column increment.

Their four source names are distinct from the 46 accepted in the previous four audited runs. The cumulative accepted count is **50 source declarations and 100 paired source/guard axiom reports**. No clean individual report from a failed module contributes to this count.

## Retained failures

The leaf/history/schedule module retains one concrete-schedule guard type mismatch at line 1351. Its clean token, HostHistory and concrete-schedule source reports do not turn that rejected module into an accepted helper. The local-pool module retains three allowed-incidence rewrite failures and seven local-host type/application mismatches. Test budget retains two failed `omega` proof attempts. All thirteen compiler diagnostics and every recovery or transitive `sorryAx` report remain in the original artifacts. Rejected modules have no accepted `axioms.json` file.

## Evidence binding

All 35 archive members equal the extracted bytes, all 34 checksum entries verify, and the exact expected file set matches. The request matches the independently reviewed fifth-batch bytes (SHA256 `aba16903f32b0dae6ab95ad8e813f98c03c4a8f7276c436d15b68ef8df6d306e`). Every source, guard, Git blob, assembled file and paired audit suffix matches the immutable remote input and prior intake review. The validation, provenance and result verification key agrees throughout.

The trigger has the immutable source checkpoint as its sole parent and changes only its request and two intake-review files. I fetched the workflow, adapter and request directly at the trigger commit; all match the reviewed bytes. Each actual command is the fixed `lake env lean` invocation on its corresponding assembled file, with the prescribed working directory and a 600-second timeout; no invocation timed out.

The before/after environment bytes agree and match all four prior runs: Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and identical nine-package, manifest and public-runtime pins. The adapter and workflow remain unchanged. No compiler, CI rerun or extra test suite was invoked by this reviewer.

This audit is limited to the reviewed hosted-runtime trust boundary. Official/catalog acceptance correctly remains false. It neither establishes the original H2 target nor upgrades rejected modules. The JSON report records complete hash bindings, accepted names and retained failures.
