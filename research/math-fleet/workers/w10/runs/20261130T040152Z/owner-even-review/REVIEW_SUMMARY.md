# Checked owner integration: every even index

The source at [e4a884b2acd629840d40532801c87c9a497bd891](https://github.com/tharunekam/open-math-agents/commit/e4a884b2acd629840d40532801c87c9a497bd891) proves that the literal A086811 rational expression is an integer for every even natural number n >= 2 and every prime q > n. The independent statement review checks the original coefficient ring, divisor set, scaling factor and denominator, the discharge of all auxiliary arithmetic conditions, and the exact value 3 at n = 2.

The named theorem is OMA.Research.A086811.scaledCyclotomic_is_int_of_even. Its only hypotheses are n >= 2, Even n, q.Prime and n < q. EvenGuards.lean writes the full catalogue formula explicitly and applies this theorem. The unfinished catalogue theorem is not imported.

## Native evidence and independent archive readback

[Run 46357410448](https://github.com/tharunekam/open-math-agents/actions/runs/46357410448), job 141644626965, completed successfully at that exact commit. All 17 modules and the additional axiom audit exited zero. The 114 unique raw axiom reports exactly match the manifest and JSON report. Each uses only propext, Classical.choice and Quot.sound, or a subset; the final theorem uses exactly these three.

The mathematical reviewer inspected the decoded job evidence. A separate archive consumer downloaded artifact 15349485453 and verified its complete ZIP digest, exact member set, source and manifest hashes, all compiler checks, regenerated audit input, all raw axiom reports, and matching runtime records before compilation and in the final report. It also compared the manifest with a fresh immutable GitHub read and the source bindings with the immutable directory's Git blobs. Reproduce this with verify_archive.py, the archived ZIP, and the verification directory at the pinned owner commit.

ZIP SHA256: a7b3e68d6bb153c0061a4b37c2e67946039f621dfcb993c7a81445d752c1428b.
Manifest SHA256: 24379472803db0b6fb1e3318a855fa241b1912128c87e6c294ef58da44f59635.
Public GitHub artifact metadata binds the archive to the run and source commit; the archived report itself contains no commit identifier.

The inspected runner invokes native Lean for every module and AxiomAudit, with new candidate build outputs, exact source/import inventory, pinned dependencies, and a fixed axiom allowlist. The workflow checks out the exact commit, disables persisted credentials, and has contents-read permission. Runner SHA256: f924d751ead55873a43c1e020e74dc6e60c36b8066acf80c8db444b4920125cc. Workflow SHA256: d9f566d8f9ecc48cb06762d2e5b8995518585ccf5157e73bb8aef3713f46afad.

Observed runtime: Lean 4.33.1, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Existing prebuilt dependency imports were reused. This review does not attest a clean dependency rebuild or independently establish those imports' origin, and did not run Lean again.

## Research boundary and reuse

This establishes the even-index integrality assertion. Odd-index formalization, general nonnegativity, and the full catalogue conjunction are outside the checked conclusion. No official catalogue acceptance or novelty is claimed. The 114 targets include definitions and support declarations and overlap with the w10 helper pipeline; do not add those counts as disjoint contributions.

The owner reused this repository's w10 coefficient/divisor components, discharged their numerical hypotheses using primorial arithmetic and Bertrand's theorem, and proved the n = 2 endpoint separately. The successful compiler repair added explicit coefficient simplifications without changing theorem signatures.

The [w10 checkpoint](https://github.com/tharunekam/open-math-agents/commit/4b975a949271ed3f354c75fb25891e224b587d54) separately preserves the negative complete fourth-order component at degree 106. This refutes the orderwise positivity condition, not the full sum over even orders. Those original files and their scope review remain unchanged.

Publication paths are confined to w10's research run and state in tharunekam/open-math-agents. Signed artifact locators, binary archives, private workspace paths and internal conversation identifiers are excluded.
