# Fourth hosted run: independent artifact audit

**The evidence audit passes. The run as a whole is REJECTED. Seven matching-damage declarations are kernel-checked; the other sixteen requested declarations receive zero acceptance credit.**

Run `46363804420`, attempt 1, ran from workflow commit `cedd5f737d7d95177646618aeb3b9f748e8324ab` in `tharunekam/open-math-agents`. GitHub reports `completed / failure`. Its immutable input commit is `8eac5df8dadc0925a8fa86e806ad13ffb1b59bab`. Artifact `15351865444` has ZIP SHA256 `6193b57296d0cfded0a1811444993f19144cd81fd216fe7308c392772409af4e`, matching the independently fetched GitHub artifact digest.

| Helper | Compiler result | Source declarations accepted | Accepted paired axiom reports | Compiler errors |
| --- | --- | ---: | ---: | ---: |
| leaf-history | Rejected, exit 1 | 0 of 11 | 0 | 4 |
| matching-damage | Kernel-checked, exit 0 | 7 of 7 | 14 | 0 |
| frozen-tests | Rejected, exit 1 | 0 of 4 | 0 | 4 |
| residual-pool | Rejected, exit 1 | 0 of 1 | 0 | 2 |

## Accepted result

The actual matching-damage compiler log contains all fourteen requested source/guard axiom reports. They agree exactly with `axioms.json` and the structured result, and depend only on `propext`, `Classical.choice` and `Quot.sound`. The compiler exited zero without a timeout, error or `sorryAx` report. The seven accepted source declarations are row-damage sum and credit bounds, weighted-column damage, the column preimage identity, the label-weight/fiber identity, and eligible weighted-column sum and credit bounds.

These seven source names are distinct from the 39 accepted in the first three audited runs. The cumulative accepted count is therefore **46 source declarations and 92 paired source/guard axiom reports**. This count does not include any partial success from a rejected module.

## Retained failures

Leaf/history retains four type-mismatch diagnostics: two token-source sites and two original-history guards. Frozen tests retains four literal-guard type mismatches. Residual pool retains the two unknown-identifier diagnostics for `x` at the same source line. All recovery and transitive `sorryAx` reports, complete compiler logs and nonzero statuses remain present. No `axioms.json` acceptance artifact exists for any rejected helper.

## Exact evidence binding

All 35 archive files equal the extracted bytes; all 34 checksum-manifest entries verify and the exact expected file set matches. The request equals the pre-run reviewed request (SHA256 `6a016fbbdc6778d28f17c043c1fe0effea74abbfac895dadcd5ed104f028a568`). All eight input source/guard files match the immutable remote bytes independently fetched during the fourth-batch intake review, including Git blobs and SHA256 values. Every assembled file and paired audit suffix reconstructs exactly.

The trigger has the input checkpoint as its sole parent and changes only the request and the two intake-review files. I independently fetched the exact workflow, adapter and request at the trigger commit; they match the reviewed bytes. The request/validation/provenance/result verification key agrees throughout. Each invocation is the fixed `lake env lean` command on its exact assembled file, in the pinned environment, with a 600-second timeout and no actual timeout.

The before/after environment bytes agree and match all three prior runs: Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and the same nine package revisions, manifest and public runtime pins. The adapter and workflow hashes are unchanged. No compiler, CI rerun or additional test suite was invoked by this reviewer.

This is helper verification within the reviewed hosted-runtime trust boundary. The artifact correctly leaves official/catalog acceptance false. It neither proves the original H2 target nor converts failed modules into checked results. The JSON report records every binding, accepted name and retained failure.
