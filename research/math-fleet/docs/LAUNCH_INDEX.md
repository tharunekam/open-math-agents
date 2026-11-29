# Ten-worker launch index

Use exactly one worker prompt per ChatGPT session. The same worker ID is used by its scheduled task, when the deployment manifest confirms one exists. Do not create another timer from a manual chat: a manual session and its timer deliberately share the same run lease.

Prepared prompts are not evidence that ten sessions or timers are running. Public DEPLOYMENT.json records worker titles, schedules, supported scheduler capacity, and observed run status. Actual automation IDs remain in the controller's private mapping; immutable MANIFEST.json configuration is separate from mutable deployment observations. The launch controller preserves unrelated tasks. Use an actual model selector for the requested 6 Pro when available; the text of a prompt cannot select or verify a model.

| Worker | Initial focus | Prompt | First concrete action |
|---|---|---|---|
| w01 | Analysis; lightweight coordination | [w01.txt](../prompts/w01.txt) | Refresh Green 65 dependencies and verify the existing Abel helper |
| w02 | Graphs and matchings | [w02.txt](../prompts/w02.txt) | Check the factor-cut helper and finite Hall gadget route |
| w03 | Group-counting asymptotics | [w03.txt](../prompts/w03.txt) | Inspect the remaining Erdős 1162 counting-to-asymptotic obligations |
| w04 | Algebra and enumeration | [w04.txt](../prompts/w04.txt) | Verify the Erdős 1160 deficit helper and isolate its missing inputs |
| w05 | Discrete geometry | [w05.txt](../prompts/w05.txt) | Advance an eligible Erdős 101 overlap-counting obligation |
| w06 | Binomial divisibility | [w06.txt](../prompts/w06.txt) | Continue Erdős 396 from the verified prime-power exclusion lemmas |
| w07 | Cyclotomic sequences | [w07.txt](../prompts/w07.txt) | Inspect OEIS A215041 discriminant formulas and prime-power reductions |
| w08 | Plane geometry | [w08.txt](../prompts/w08.txt) | Refresh Erdős 827's rich-radius branch and pending dependency proofs |
| w09 | Sequence integration | [w09.txt](../prompts/w09.txt) | Reconcile A117547's pending proof, then develop an available owned obligation |
| w10 | Independent review; CI follow-through | [w10.txt](../prompts/w10.txt) | Review exact artifacts and existing PRs; inspect A293715 if no review is actionable |

The seeds are research starting points, not promises of easy or unclaimed problems. Their exact IDs were checked against the SHA256 modulo-10 ownership rule. Children can hash to different workers: compute ownership for the actual returned target, including every suffix. Resolve a transfer through CONTROL before changing development ownership.

Every worker loads [OPERATING_PROTOCOL.md](OPERATING_PROTOCOL.md), resumes its checkpoint, acquires fenced leases, and proceeds through source research, Lean development, independent review, the official checker, submission, and merge tracking. It commits actual artifacts and evidence to its own research branch. Pending external work and unavailable capabilities produce precise handoffs; they never justify fabricated checks or duplicate submissions.

All runtime mutations and official checks sharing one checkout require the same exclusive runtime lock. Parallel mathematical work can continue while those resource-sensitive operations queue. The existing runtime and cache should be reused rather than installed ten times.
