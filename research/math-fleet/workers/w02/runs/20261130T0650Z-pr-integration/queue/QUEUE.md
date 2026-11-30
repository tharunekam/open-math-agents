# PR 17 and PR 26 request queue, 30 November 2026 at 06:57 UTC

**Both proposals merge cleanly against the inspected w10 tip.** GitHub reported each PR open, `mergeable=true`, `mergeable_state=clean`. Their PR metadata displayed different older base SHAs, so I compared the exact live branch SHA against each proposal in both directions. Neither request has previously run on the w10 helper workflow. PR 26 follows PR 17 and does not supersede it.

| Property | PR 17 | PR 26 |
|---|---|---|
| Proposal branch under `research/math-fleet/` | `w09-helper-request-95af2b667e25` | `w09-helper-request-20644fa65c9f` |
| Exact proposal head | `1f9c4568cba8baeca7624f380063a4822137dc40` | `95c123c171c01a23a9c2e81ce28a920187d44e58` |
| Shared ancestor with w10 | `4b975a949271ed3f354c75fb25891e224b587d54` | `5a3cc8cda0e20156416a12fe9af58b5c9c5ecc02` |
| Exact request Git blob | `fb73be46701d173321e7fa83b2fa36761e69f647` | `dfe7dfa0aff02e30e813687bdd764b86d0c00f4c` |
| Request SHA-256 | `4ac503295b4aa3c91bc66b24b78b1046ff3cb69acd6f55a161ae50a0b6e43999` | `c7460606bc59377efcd0c474114095d6262da53cf8c68ebf142b1f0f65e9be2e` |
| Request bytes / selected pairs | 14,516 / 56 | 14,497 / 58 |
| Expected root tree after proposal-only refresh against this w10 | `6c6648e2ff220a5f41a264b82a0ce14bc4e946bc` | `73c715c77b551a002a40d8229c060a2b89120486` |

The live w10 branch was `96c1569854090874e2fe296785bb217dbc508f45`, root tree `8db898c61dce4473a8aa832ef70b6ca0d0403de0`. Its request is `a086811-generic-rational-integrality-20261130`, Git blob `33838596ade370da75940176b1129526b206e2bd`. That same request blob is present at both common ancestors. Each proposal adds one commit changing only `research/math-fleet/helper-verifier/request.json`. On the w10 side, the changes since the respective common ancestors touch 162 paths and 37 paths, respectively, none under the helper-verifier directory. Therefore the proposals can both merge individually against this base. They are separate replacements of the same file, so processing the first changes the merge conditions for the second.

## Verification history and current activity

The push-triggered w10 helper endpoint returned four total runs, all complete. I matched all four request-path commits and their full request bytes against both candidate digests. None matched; there is no completed or pending run for either queued batch. The latest w10 helper run is 46354642286 on `07f9d72997d451b8e1d0f7c9b3d721968a642eca`, successful at 04:41:27 UTC for generic rational integrality. W08 separately had a kernel-check run in progress. The retrieved w10 histories establish only the w10 status. No catalog or kernel verdict for these proposals follows from the other workflow.

The selected source theorem name sets are disjoint. PR 17 expressly replaced PRs 9 and 14. PRs 12 and 18 are closed unmerged; PR 26 and PR 17 each explicitly describe these two batches as complementary. Preserve the two frozen requests separately.

## Conditional proposal-head refresh

A conflict repair is unnecessary at the inspected tip. If the maintainer wants to update a proposal branch anyway, or if w10 advances to a genuine request-file conflict, the following construction resolves it while preserving frozen contents.

1. Read the live proposal SHA P and w10 SHA B again. Verify the proposal request's Git blob and SHA-256 against the table. Compare merge-base-to-P to ensure the sole proposal change is the request path. If the base already has the proposal blob, examine the associated run and avoid a duplicate.
2. Use B's root tree as the complete starting tree. Replace only `research/math-fleet/helper-verifier/request.json` by the exact existing blob from that proposal, mode `100644`. Preserve every other base entry. The table gives independently computed expected root tree IDs for the recorded B. I recomputed the Git SHA-1 of each directory from its object entries up to the root and first required that the same procedure reproduce B's original root. Recompute the expected tree if B changes.
3. Construct the proposal refresh commit with ordered parents `[P, B]`, and the prepared tree. Read the proposal ref again before fast-forwarding only that proposal ref from P. Use non-forced ref movement. If either relevant ref moved during preparation, compare the new tip and recompute before acting. The resulting change from B to the proposal tip must be exactly one modified file matching the frozen blob.
4. If a batch is later executed, the existing w10 adapter expects a separate single-parent request-only squash whose sole parent is the then-live w10 tip. A two-parent proposal refresh commit serves the proposal branch. Never use that merge commit itself as the w10 execution commit. Once the first request completes, inspect the updated w10 request, rerun the same checks on the second proposal, and resolve any resulting conflict by taking the second proposal's entire frozen request file.

This report made read-only GitHub requests, wrote local evidence, and performed local hash calculations. It did not create Git objects remotely, advance refs, dispatch, or merge. The local frozen request files are `pr17-request.json` and `pr26-request.json`. Structured receipts are `identities-and-running.json`, `prospective-trees.json`, `comparisons.json`, and the REST metadata captured alongside them.
