# A303429 finite proof completed

PR27 is merged into main at `56874291a02b0ae0984d9e390993087dd65f5ea4`. The actual merged proof blob `14cd632e725acc6416e50d5c5f5af726077cca7f` matches the exact independently reviewed source accepted by unchanged official run46371970653. The literal target is `OMA.R_oeis_a303429_R1.H1`; every2<=n<=200 has the required natural witnesses, and n=0,1 are vacuous. H2 for n>200 and the unrestricted conjecture remain open.

This pass has now merged three proof PRs: the independently reviewed existing Erdős827 leaves20 and22, and the newly authored finite A303429 proof27. The current checkpoint includes the actual downloaded verdict and an independent CI audit. The initial lint-only rejection and namespace repair are documented in the PR history. No checker, source statement, reduction, or allowed-axiom policy was changed.

The full coordinator record retains stage `official_checked` because its legacy submission URL validator points outside the selected repository. The actual selected-repository merge is recorded explicitly in MERGE_RECEIPT.json and worker state; no other-repository submission or acceptance is claimed.
