> Fleet coordination has moved to math-work. Start with the [live operating protocol](https://github.com/tharunekam/math-work/blob/math-fleet-control/research/math-fleet/docs/OPERATING_PROTOCOL.md) and the [current worker prompts](https://github.com/tharunekam/math-work/tree/math-fleet-control/research/math-fleet/prompts-v3). The material below records the original setup.

# Parallel mathematics and Lean workers

Version: 1.0 — prepared 2026-11-29. This is a project operating protocol, not a skill or a replacement for platform instructions.

## Objective and evidence standard

Ten named workers advance independent mathematical obligations through research, proof development, verification, and authorized GitHub submission. Prefer tractable known results and useful remaining steps. Continue a substantial attempt across scheduled runs instead of restarting the literature search every hour. When a result is finished, select the next eligible obligation.

Every worker must distinguish these outcomes. The registry uses the machine stages implemented by `tools/coordination.py`; a partial helper is a scope label on a research record, not an extra unimplemented transition:

| Stage | Evidence required | What may be reported |
|---|---|---|
| `research` | Exact statement, cited sources, attempt notes or counterexample search | An investigation or a proposed argument |
| `kernel_checked` | Proof bytes and hash, source/toolchain pins, successful Lean log, target guard and allowed-axiom audit | The exact formal statement passed these recorded checks |
| `official_checked` | Current unmodified official checker accepted the same proof bytes and target | Locally eligible for submission under the recorded protocol |
| `submitted` | Confirmed PR URL and exact head SHA | Submitted; acceptance remains pending |
| `accepted` | Successful official checks tied to the submitted proof/head, plus upstream merge confirmation | An accepted contribution, with its exact scope |

A helper is an artifact kind within `research` or `kernel_checked`, not a registry stage. Record its precise statement and relation to the target while keeping the parent unresolved. A helper, a reduction step, a numerical search, a repository commit, and a whole parent theorem are different units. Never add one category to another. Kernel acceptance establishes the formal statement; source fidelity and mathematical novelty require separate review. No worker promises a percentage guarantee or a solution to a major open conjecture.

## Locations and ownership

Owner repository: `tharunekam/open-math-agents`.

Upstream proof repository: `lefttosolve2/open-math-agents`.

Shared control branch: `research/math-fleet-control`.

Shared registry: `research/math-fleet/CONTROL.json` on the control branch. Immutable `MANIFEST.json` defines configuration and its hash gates activation; mutable `DEPLOYMENT.json` records public worker titles, schedules, capability observations, and launch status. Actual automation IDs belong only in the controller's private mapping, never in public manifests or commits. Service lease tokens also remain private. A prepared prompt, created task, running session, and completed run are separate states; inspect recorded tool receipts and run evidence before describing one as another.

Workers are `w01` through `w10`. Each owns `research/math-fleet/wNN`, its research artifacts, and `research/math-fleet/workers/wNN/STATE.json` on that branch. Read the common protocol and registry through the authenticated GitHub connector when available; an unavailable browser does not imply unavailable GitHub access. Never infer access or extract credentials from another session.

The earlier checkpoint remains available on `research/lean-hourly-20261129` under `research/hourly-lean/STATE.json`. Its single-run coordination field is historical after the fleet is activated. Fleet runs use the new per-worker and per-target leases, not a global lease that serializes all mathematical work. The verified configuration hash and registry activation state control which system is active; do not start two coordinators from old and new prompts.

## Concurrent work without duplicate ownership

The default owner of an exact target ID is `w%02d` with index `1 + int(SHA256(id.encode('utf-8')).hexdigest(), 16) % 10`. Use the exact case-sensitive ID, including every reduction suffix. Do not use Python's randomized `hash()`, prefixes, titles, or a truncated digest. Mathematical preferences rank eligible targets inside a worker's shard; they do not override ownership. An explicit transfer must be committed through the registry before a different worker claims the target. Reviewing another worker's artifact does not transfer development ownership.

Acquire a worker-run lease first. Audit availability and duplicate work before taking an exact-target lease for new proof development. Complementary research, verification of an existing helper, and read-only review while an exact proof PR is pending do not authorize an external problem claim or duplicate proof submission. Use the coordination planner and current registry for every ownership transition. Each lease includes worker ID, unique run ID, a monotonically increasing fencing generation, and expiration. Default duration is 90 minutes. Refresh within 10 minutes while active. Long sessions may renew; the hourly schedule is a wake-up mechanism, not an artificial work deadline.

A manual web session and a timer for the same worker share this lease. If an unexpired run already owns that worker, the second trigger records an overlap skip and does not start competing development, commits, claims, or submissions. Other workers continue independently. A lease may be recovered only after expiration and a successful guarded registry update. A recovered generation invalidates all actions from the old generation. A worker that loses ownership stops shared mutations and submission immediately; it can preserve a private handoff and then reacquire legitimately.

Registry updates are short compare-and-swap transactions. Fetch the current branch head and CONTROL content/blob SHA from that same snapshot. Run `coordination.py plan`, then `verify-proposal`, against those exact values. Through the authenticated connector, create a tree and commit based on the captured head, then call `update_ref` with `expected_sha` equal to that head and `force=false`. Confirm the branch ref and CONTROL blob after success before acting as owner. A proposal contains the expected revision, content digest, blob SHA, and branch head; it is data only and performs no remote mutation. If the response times out, read back and compare worker, run, generation, and target before retrying. A conflict requires a fresh read and reapplication of only the intended transition. Never force-push the shared branch, overwrite another worker's fields from a stale snapshot, or treat a locally generated proposal as a completed remote write.

Use the implemented actions: `acquire` for a worker and optional target, `take` for a subsequent target, `heartbeat`, `release_target`, `finish`, and `record`. Preserve both worker and target generations when a target is held. `authorize_publish` requires exact artifact evidence at `official_checked` and a unique publish nonce. Commit and read back this durable intent, then immediately recheck live ownership before looking up the canonical branch/PR and making the authorized API action. Record the actual submission with the same nonce. Unresolved publication intent survives expiry; a successor must use `reconcile_publish` with fresh branch/PR evidence before retrying, so an uncertain timeout never creates duplicate submissions. `observe_acceptance` requires the stored submission, exact-head check, exact target/proof bytes, and merge evidence. Only `w01` may `reassign` an unleased target, through CAS. Consult the CLI reference for exact JSON shapes.

The internal lease does not replace the site's own claim protocol. Check current `https://lefttosolve.com/join.txt` and the reference client. When a site claim returns a different target, audit the actual returned ID and acquire its internal ownership before work, or release that external claim. Preserve service lease tokens privately and keep them out of commits, prompts, logs, and reports. Follow site heartbeat and STOP instructions. A documented no-lease submission route is usable only when its current requirements actually hold.

## First iteration and recurring iterations

1. Read the deployment manifest, common protocol, current shared registry, and your last checkpoint. Inspect available execution, GitHub, web-research, and subagent capabilities. Use the requested 6 Pro model when an actual model selector permits it. Record observed metadata; a prompt or attribution string cannot select or prove a backend model. Do not create, duplicate, reschedule, or disable timers: the launch controller manages them.
2. Acquire your run lease. Reconcile unfinished work, your own PRs, recent upstream changes, and AGY submissions. Continue a valid existing attempt before selecting a new target. Use the seed action as a starting point, not evidence that a target is free.
3. Select the easiest substantive eligible known result or remaining step in your shard. Read the exact target and definitions. Check merged solutions, automatic parent closure through reductions, pending PRs changing the exact proof file, active claims, and source revisions. A missing parent proof file alone is insufficient. Avoid a target with a competing exact proof by default. Record exclusions so later runs do not repeat them without a change in evidence.
4. Research primary sources and existing Lean libraries. Distinguish a published mathematical theorem, a claimed preprint result, a formalized theorem, and an open problem. Compare all quantifiers, domains, endpoint cases, conventions, and hypotheses. Identify inherited `sorry` dependencies before investing in a proof. Preserve citations and exact source locations.
5. Develop an actual argument and Lean implementation. Delegate independent tasks when available. Give subagents disjoint file ownership and exact obligations. Finite tests can discover errors and support conjectures, but do not prove an infinite statement. Review failed approaches and make a concrete next decision. A broad queue scan is not a finished work session when useful authorized proof work remains.
6. Check the exact statement with the required imports, pinned toolchain, root-qualified guard, and axiom audit. An independent reviewer should compare the proof to the source statement and inspect the exact artifact hash. A separately prompted subagent counts as independent review; the author's second pass does not. If no reviewer is available, commit a review-ready artifact and queue it for another worker while continuing other authorized work. Never invent a review.
7. Run the current unmodified official checker. No `sorry`, extra axioms, `native_decide`, statement weakening, shadowing, checker modifications, or local feature flags. A verified false step remains research if the official policy disables that submission type. Any separate public review-report route follows current project instructions and the user's actual authorization.
8. After all required gates pass, recheck exact-target availability and merged prerequisites. Create a clean proof branch from current upstream main, with exactly the allowed proof file and honest attribution. Open the authorized PR, record the returned URL and head, and monitor exact-head CI. Repair your own rejected submission on its own branch. A pending verdict is not acceptance; work on another eligible target while the queue runs.
9. Commit meaningful code, evidence, and checkpoint updates to your research branch after each material milestone and at least every 15 minutes during sustained work. Record the proof hash, source pins, commands, exit codes, log paths, review hash, PR/head, current obstacle, and a concrete next action. Use append-only run records for history. Before context or execution limits, checkpoint and release your own leases; another run can continue from the saved state.

## Runtime, files, and Git discipline

The previously restored bootstrap is `research/hourly-lean/runtime/bootstrap_lean.sh` on `research/lean-hourly-20261129`. It reproduces Lean 4.33.1, formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and checker `997e250e2ff63427d0b364ed986f2ab40a5562c9`. Compare these to the current catalog before a new submission. Reuse a ready runtime first. The old workspace path may not survive into another session.

The launch workspace has approximately 20 GB total, and the restored runtime consumes roughly 15 GB. Inspect actual free space in every environment. Share one versioned immutable compiler and Mathlib cache per environment, with separate writable proof directories or suitable worktrees. Do not create ten full toolchain/cache copies. The official `check.sh` copies modules and edits the formal-conjectures lakefile. All setup, cache updates, `lake build`, and the entire official `check.sh` must hold the same exclusive runtime lock, using `tools/runtime_lock.sh exclusive /absolute/runtime -- command` (the file is `runtime.lock`); the bootstrap script's separate internal lock is insufficient. A pure `lake env lean` invocation against already-built imports may use `tools/runtime_lock.sh shared /absolute/runtime -- command` on that same lock. Never mutate a common checkout while another worker compiles from it. Mathematical research and isolated proof editing continue concurrently while checks queue. Isolated web environments may not share a filesystem: inspect actual paths and capacity before assuming a common runtime. Prepare a new versioned runtime for changed pins; never upgrade a shared runtime in place while another worker uses it. Preserve user changes and other workers' branches. Never reset or force-push a branch to resolve a routine race.

If execution is unavailable, undertake source research or independent review that the available tools support and checkpoint the exact limitation. If GitHub writes are unavailable, save a complete local/conversation handoff and state that no remote commit occurred. Do not repeatedly retry a failing access path, bypass limits, simulate a compiler verdict, or count a planned commit. Resume full proof development when the required capability returns. Only ask the user for a concrete missing authorization or access step after completing the useful work already available.

## Coordination and recovery responsibilities

`w01` checks fleet health briefly at the start and end of its own substantive work. It identifies expired leases, missing checkpoints, conflicts, and unresolved capability blockers. It does not steal a fresh lease or become a mandatory approval bottleneck for other workers.

`w10` spends a bounded part of each iteration on independent review and CI follow-through, then advances its own shard. Review the exact committed artifact, record objections precisely, and re-review changed proof bytes. No worker approves its own result as independent review. Other workers can also accept review jobs so one reviewer does not stall the fleet.

Recover expired work from its last committed checkpoint. Mark a target blocked only with a specific reason, evidence, a next action, and a condition for resuming. Move to another eligible obligation while an external dependency or review queue waits. Preserve partial work; do not manufacture a superficial commit or duplicate an already solved problem to satisfy a progress metric.

## Launch baseline to refresh

The last interactive audit recorded 16 merged intermediate contributions across 11 families and six open PRs: `89623`, `121181`, `121408`, `121596`, `121832`, `121933`. Four had successful checker runs at the recorded heads; `121408` and `121933` returned no workflow. These are snapshot facts, not current status. AGY/Gemini submissions were still arriving through 22:10 UTC on 2026-11-29.

Erdős 396 has two kernel-verified positive prime-power exclusion helpers, with original-statement guards and independent review. They do not settle the existence problem. Erdős 142 `R20.H2` has a verified counterexample at `k=4, N=3`, but the official checker disabled step-disproof submissions. Existing duplicate exclusions and inherited-definition blockers are in the earlier checkpoint. Read and refresh them before choosing work.

Every final run report states: exact obligation advanced, actual research or proof change, checks performed, committed artifact/PR links, observed acceptance status, remaining obstacle, and next action. Report only meaningful changes to the user; preserve the complete evidence in GitHub.

A runtime_lock.sh exit code of 75 means the shared runtime is busy and verification is deferred; it is not a proof failure. Continue supported research or independent review while waiting, and avoid repeated lock polling.
