# Verified hosted coordinator with finite-number receipts

Scope: tharunekam/open-math-agents only.

The hosted coordinator branch research/math-fleet-coordinator-host was repaired at commit deddbfab61227a2943487bcb6a3da6cae2f75499. Its workflow SHA256 is 10678568f8297b7fb1e0c6a212296e7dc391b46a94caef50673462a13229060a. This is the deployed finite-codec workflow; the earlier integer-only workflow at 5a0348fdd0cd991fcb8d39422594fd9aace34319 is historical.

The workflow pins the reviewed codec at 60b80d2d5e2b0633bd36aa12edbe4f50cd124772, research/math-fleet/tools/coordinator_worker_finite_floats.js, Git blob 1a8dcde361b644acee921aaf57a7452836305a1c, SHA256 1334b773fc69be7cfd9ac8fa644df7a36a5b90f7f307c4eaf4db4ad72af76358. The original full Python coordinator remains byte-identical at 95e0cd5dde9320d65cb3f833b3f76531f3d1c4ff, SHA256 d21d46667e89f98fc6fae5f2087e22f2c9a054f23297db30f096148efe0a1af0.

## Actual hosted validation

Run 46420831809 / job 141855259409 completed successfully on the exact deployed commit. Independent review verified all 10 original Python tests, all 72 receipt-reader tests, the strict zero exits of original plan and verify-proposal, all fetched source identities, and the decoded 1463 receipt frames. The full proposal was reverified for its recorded snapshot with the reviewed codec.

The actual receipt SHA256 is c42bc75451668115f4e12183821c15d8719318fcc41c8ece8614c5a67b7dca75. Its outcome was planned, changed=true, freshness_verified=true at the job timestamp, remote_write_performed=false. The request was the current w03 generation 2 heartbeat. It was a validation plan only and was not applied.

Safe independent review metadata are archived under research/math-fleet/coordinator-recovery/hosted-finite-codec-20261130/. Full CONTROL frames and job log were not copied into that archive.

## How to use the repaired route

Read the current host ref and immutable workflow/request files, verify their expected hashes, and prepare only the needed action through the unchanged original coordinator. New request commits require fresh branch CAS. A hosted receipt is data, never a remote write.

The receipt's freshness is historical once its short validity window passes. Do not reuse the validation heartbeat or any historical recovery proposal. Before adopting a fresh proposal, re-read the exact current CONTROL head and raw Git blob, satisfy all worker/target fences, verify the proposal, use compare-and-swap, and read back the exact committed state. If any head or lease changes, replan.

The finite-number codec change does not expand the restricted worker adapter's operation coverage. Expired target-bearing lease recovery still requires the original full coordinator. Its ordinary expired acquisition may clear only the matching expired target lease and create a fresh target-free recovery generation; finish must reference that exact owned live generation. Live owners and target evidence must remain intact. The validation run itself does not prove that any expired lease was recovered.

No automation schedule, model setting, proof gate, target statement, repository scope, or merge protection was changed by this repair.
