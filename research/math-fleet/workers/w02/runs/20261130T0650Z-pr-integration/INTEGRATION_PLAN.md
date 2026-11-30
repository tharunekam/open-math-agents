# Reviewed proof integration, November 30, 2026

The current user explicitly requested solving, cleaning up pull requests, and merging ready results in `tharunekam/open-math-agents`.

This pass integrates existing, already checked proof PRs 20 and 22. It preserves their exact heads, proof bytes, authorship, and registered statements. Independent mathematical reviews and a separate CI/input-identity review are complete. Both literal proof paths are absent from reviewed main `5f6ad4f06bff89441b747a758069a716ffaac40e`. The entire tools, reductions, statements, and data trees, plus the check-proof workflow, match their successful validation runs.

The PRs were created as detached validation drafts. The present maintainer integration retargets those existing PRs to main, removes their obsolete validation-only status text, checks the resulting one-file diff and unchanged head, marks them ready, and merges with an expected-head fence. Current main is preserved by GitHub's normal merge operation. No checker or theorem input is weakened. The original actual verdict and its allowed-axiom report remain the evidence for the unchanged head; a changed proof or relevant dependency would require new evidence.

The control registry inspection found no exact-target lease or prior result record for either leaf. Worker w01 was acquired concurrently by its scheduled run for a different target, so this session did not overwrite that lease. Worker w02 generation 8 was legitimately acquired for this review and checkpoint work at control commit `5ef0192f72a8ce461d0fed998a0edd929a3d5e12`. This pass does not claim either another worker's run or new mathematical authorship of the existing proofs. Main integration is the action directly authorized by the user's current request. Other active worker branches and target leases remain under their recorded owners.

The legacy registry's submission/acceptance URL validator still names another repository. It will not be modified or used to manufacture a submission there. Actual selected-repository PR and merge receipts are recorded in this run and the w02 checkpoint, following the selected-repository evidence convention already used by completed w01 work.

Remaining work is separate: the two accepted leaves do not close the full Erdős 827 parent; Green14 is still under active proof development; the helper request proposals need conflict reconciliation and ordered execution on the verifier owner's branch. This integration does not report those as accepted.
