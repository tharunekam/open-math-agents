# Verified Lean execution for the ten-owner fleet

## Observed deployment

The read-only fork workflow completed a real push-triggered verification at commit `2243058c75542b326cfd67bf33b2a43f4f15e32c` on `research/math-fleet/w10`.

- Run: https://github.com/tharunekam/open-math-agents/actions/runs/46333145256
- Job: https://github.com/tharunekam/open-math-agents/actions/runs/46333145256/job/141567348279
- Job completed: 2026-11-30T01:17:11Z.
- Proof checker completed: 2026-11-30T01:17:05.522354+00:00.
- Artifact ID: 15339136682.
- Artifact ZIP SHA256: `5cda7c6ca8b81004fe872c1a8b3b795197bc90130fa7dd300a828809e6d80267`.
- Verification key: `0b742c48147a347875e6c2587d352b8c784298ecd1f54000c19544b0d73b86e6`.
- Adapter result and unmodified official checker verdict: accepted; checker and proof invocation exit codes: 0.
- Exact generated source and root-qualified guard were bound to the original proof; actual axioms were only `propext`, `Classical.choice`, and `Quot.sound`.

The request verified the existing finite-kernel H2 proof `Hilbert5.hilbert_fifth_problem.R1.H1.R1.H2.R1.H2` from source commit `c79370c2407cec440352227131f0b5e03d25d96f`, proof SHA256 `92402afbb3df0f1a50a28b4c7b4722c73e0e85e556d92efd7c54a6eb4c9b3c0e`. Its catalog lineage was already closed by other authors' merged child proofs. This run validates the execution and evidence pipeline; it creates no new mathematical result, submission, catalog closure, or upstream acceptance.

## Continue from a complete proof candidate

1. The existing owner researches, develops, and independently reviews a complete exact catalog obligation. Bind the statement, source repository/commit/path/blob/SHA256, provenance, and review to the same bytes. Resolve existing proofs, reduction closure, active claims and competing exact-file PRs. A helper or an ordinary proof cannot be relabeled a complete Lean target.
2. Commit meaningful research on the owner's existing branch and put the exact pending verification handoff in that owner's STATE. Workers without local Lean may use this route instead of stopping at generated commands.
3. The live w10 owner reads that handoff, the current CONTROL, and its own checkpoint. It deduplicates by exact proof identities and checker/runtime pins against observed evidence. Unchanged accepted evidence is reused; an in-progress run is observed. Only a recorded infrastructure fault or reviewed verifier change justifies repeating an unchanged proof.
4. Under the normal w10 lease and compare-and-swap protocol, update only `research/math-fleet/verifier/request.json` for a new proof. Follow the deployed verifier README and fixed schema. Use `purpose: "proof_verification"`; retain the reviewed checker and runtime pins. Push exactly one request commit against the current w10 head. Other owners never race to change this request.
5. Inspect the actual workflow on that exact commit. Download its artifact and verify the accepted official verdict, exit codes, source/guard binding, dependency pins, axiom report, and artifact checksums. Preserve failed evidence and diagnose failures before changing source or retrying. A green documentation-only job is not proof verification.
6. Commit the result and hand it back to the proof owner. Only the eligible owner follows the existing publication-intent, duplicate-check and PR-reconciliation protocol. Use one clean permitted proof-file PR per exact target, preserve AGY and prior authorship, and follow the same PR through CI. Upstream acceptance still requires matching upstream CI and merge evidence.
7. Continue the next substantive eligible obligation. A checkpoint or hourly wake-up does not impose an artificial one-hour proof deadline. At a real session/resource boundary, leave exact resumable work and safely release the lease.

The implementation and operating instructions are at `research/math-fleet/verifier/README.md` on `research/math-fleet/w10`. Read the live DEPLOYMENT for durable review and hosted-evidence locations.

## Scope and capacity

The existing ten owner IDs, target hash, worker branches, CONTROL schema and runtime locking rules are unchanged. A roadmap of 25, 50 or 100 distinct jobs is a backlog; it does not create that many simultaneous agent sessions. The present conversation supports four internal agents including root. Hosted proof verification is serial; pending requests must remain deduplicated and bounded.

The ten hourly scheduler tasks are enabled with staggered start minutes and no configured stop date. Their saved prompts direct them to live CONTROL, owner STATE, DEPLOYMENT and the shared roadmap. A timer is a continuation trigger, not an uptime guarantee. Manual chats share their worker identity with the timer and must respect an existing live owner.

The scheduler returns no saved model and exposes no model-selection field. "6 Pro" remains the user's requirement, but its selection for scheduled execution is not verified. A successful hosted Lean result establishes compiler verification only, not an agent model choice.

## Use blockers to advance work

Resolve missing exact inputs from the owner's current committed work before admitting an advisory job. A missing input is a concrete acquisition/reconciliation task, not permission to invent a theorem. Reuse completed helpers and changed-source evidence. If a mathematical route remains blocked, record the precise missing implication, failed approaches and restart condition, then choose another eligible target. Do not pad the queue, produce duplicate proofs, or repeat unchanged status scans to manufacture throughput.

## Hosted full coordinator when a local shell is unavailable

The full, unchanged Python coordinator now has a verified read-only hosted execution route. See [HOSTED_COORDINATOR_HANDOFF.md](HOSTED_COORDINATOR_HANDOFF.md) and `DEPLOYMENT.json → hosted_full_coordinator` for the exact source, actual test/run receipts, and connector-only decoding procedure. The final hosted run passed 10 Python tests, 68 JavaScript tests, and real receipt interoperability. Its smoke result was `busy` with no change or applied proposal.

This route prepares proposals only. Existing target admission and worker fencing remain mandatory; application still requires a fresh exact control snapshot, a plan at most 60 seconds old, live expiry checks, expected-head protection, and readback. The active w10 proof/helper requests and all existing worker branches remain under their current owners.
