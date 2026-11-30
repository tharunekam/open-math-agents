# Integration and proof development checkpoint

November 30, 2026, America/Chicago.

## Completed integration

PR22's fan-energy leaf was merged into main at `f25f74ac56485acdad0d952c466b0f1196f51b8f`. PR20's weighted-link leaf was merged at `8f25765fb90e6a449159638d3082a1cd62b03583`. Both actual merged proof blobs match their accepted checker artifacts, and both received independent mathematical and CI/input reviews. MERGE_RECEIPTS.json records exact evidence. The larger Erdős827 parent remains unresolved.

## New exact proof candidate

Worker w02 generation8 legitimately holds target `oeis-a303429.R1.H1`, target generation1. PR27 contains199 explicit witnesses for2<=n<=200 and two vacuous cases. The first check rejected its namespace-style declaration at the static lint gate, before Lean ran. Revision2 uses the required literal root-level declaration `theorem OMA.solution`; all201 mathematical proof branches are unchanged. Revision2 head is `a6d06e84bfb1a1b0840a8e187dda66ca2342bf54`, proof SHA-256 `92b5611d5ee7aedfe4c543f1c8d1cc8621446801f0a656254c401c8e377b128c`. Its independent source review passes. The unchanged official checker is the remaining gate before main integration. No kernel success is claimed in this checkpoint.

The source statement allows zero exponents and square bases. The proof never invokes the admitted unrestricted statement. The n>200 tail remains separate. The generation program, witness table, and independent exact-source review are preserved alongside the candidate.

## New ordinary geometric work

The remaining Erdős827 core is not implied by rearranging its retained aggregate inequalities: CORE_OBSTRUCTION.md supplies an exact integer endpoint assignment demonstrating that limitation. SATURATED_CHORDS.md proves a new necessary common-coordinate condition for saturated chords, with a separate independent review and exact37-point examples. At the reviewed no-rainbow K=58 endpoint it forces coverage of at least643 of666 chords by explicitly computable, globally edge-disjoint clique edges. It does not supply an incompatible upper bound or close the core. These are ordinary arguments, not Lean-accepted catalog results.

## Queue review

Fresh live reads found PR17 and PR26 clean against the verifier branch, with their reviewed request bytes unchanged. Neither request had run in that snapshot. No speculative conflict fix was made. The verifier branch's active owner controls ordered execution; after one request is processed the other must retain its own frozen bytes when reconciled. The exact queue report is included.
