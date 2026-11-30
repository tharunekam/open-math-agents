# W06 scoped helper verification

This adapter checks immutable helper sources and literal statement guards from
`tharunekam/open-math-agents`. It is scoped to the leased w06 worker branch and
shares the existing `math-fleet-verify` serial concurrency group. It does not alter
the w10 request, the official checker, target ownership, or catalog acceptance.

The implementation is adapted from the independently reviewed helper verifier
at same-repository commit `23d1ce8a6dbfe829ad749cb226b05e92c54b0160`.
Only the branch, workflow and request paths, display name, and test root depth
change. Exact original and adapted identities are recorded in `PROVENANCE.json`.
The 28 offline adapter tests pass; they are not Lean kernel evidence.

The initial request contains four independently reviewed helper families:
uniform payable residues (4 declarations), finite prime CRT (5), adaptive
potential and load bounds (6), and finite incidence second moments (4).
All source and guard bytes are pinned to immutable commits, Git blobs and SHA256.
Their independent source reviews and handoffs are retained under
`research/math-fleet/workers/w06/runs/20261130T040719Z/`.

The hosted workflow must record the actual pinned compiler and dependency
identities, compile the assembled source and root-qualified literal guards,
record both sets of axiom reports, and bind them to the exact request bytes.
Only a successful evidence gate establishes `kernel_checked` for these helpers.
It does not establish an official checker result, a catalog acceptance, a parent
conjecture, or a novelty claim. Failed runs retain diagnostics for repair.

Project reads and writes are confined to this repository. Public pinned Lean
and Mathlib build dependencies are used under the current repository scope
instructions. The token is read-only, checkout does not persist credentials,
no secrets are referenced, and the workflow restores but never saves a cache.

Further requests must preserve the exact event and one-commit path fences.
Do not combine a workflow/request-triggering change with source, STATE, or
other paths outside this adapter directory and its one workflow file.
