# Minimal repair of the linear automorphism helper

## Actual failure and correction

Hosted verification run 46372248995 rejected the original helper: Lean exited with code 1 without a timeout. The artifact source is byte-identical to the frozen `LinearAutomorphismSubgroupBound.lean` at SHA-256 `020c981aaca41ce522290a8fbed4e7545e48da0ca4aea1b58e350ad58e9634d9`. Its three originating diagnostics are `Unknown constant Subgroup.closure_le.mpr`, at assembled lines 40, 47, and 151. Each has a cascading `No goals to be solved` diagnostic. They occur in the copied generator proofs `closure_le_closure_prepend`, `closure_prepend_le`, and the zero case of `exists_tuple_with_order_growth`. Failed elaboration also causes unacceptable `sorryAx` reports downstream; the original helper was not accepted.

The parent independently read the pinned Mathlib primary source, `Mathlib/Algebra/Group/Subgroup/Lattice.lean` at commit `0df444a360eaa60ab8c11dca51a86af692955474`, and confirmed that `Subgroup.closure_le` takes the target subgroup explicitly. Each failing proof application is changed from `apply Subgroup.closure_le.mpr` to `apply (Subgroup.closure_le _).mpr`. The expected goal determines the explicit target subgroup. No proposition or hypothesis changes.

## Frozen repaired bytes

The repaired complete helper is SHA-256 `52714416471ba4c96f7b48b7da6ef6202e57545fdd2a374ad13feebd8f7735da` (20,763 bytes). Its repaired standalone generator dependency is SHA-256 `13e71b206a61a0b0d03f27dccdfd3c49a6d23d474a94db0993bf716f1f2442a9` (8,369 bytes). The full helper's embedded generator hash comment is updated to that dependency hash. Apart from this provenance comment, precisely those three proof expressions change. Reversing the three expressions and the hash comment reproduces every original byte. The 26 public theorem statements are therefore unchanged.

The existing full-type guard is reused byte-for-byte at SHA-256 `83320a0277f4e9530053357c187724eed3edac8a67a611f5d13df0ae84788950`. All original source files, existing requests, guards, verifier files, and downstream frozen bundles remain unchanged. The standalone repaired dependency is supplied so later assemblies can make their dependency replacement explicit; no such propagation is performed here.

## Validation boundary

The unchanged adapter's lexical source policy and byte assembly pass locally. The preview assembled file is SHA-256 `a84ac62e6e4fadfb24a6fc109bcceb1d14bedcb6bbb0f881f3d56bafa1c41aff`, containing all 26 requested source/guard pairs and all 52 required axiom-print commands. This preview is not a newly bound immutable request.

No Lean compiler was run for these repaired bytes. They require independent review, immutable publication by the parent, and a fresh hosted verifier run. An axiom report emitted during a failed compilation does not establish helper acceptance. This packet changes no guard, runtime pin, acceptance criterion, or verifier policy.

## Provenance

All project inputs and output copies are from this conversation's work on `tharunekam/open-math-agents`. The only dependency API evidence used for this repair is the parent's targeted read of the already-pinned public Mathlib source. The actual CI log and invocation are hash-bound in `REPAIR_CHECK.json`; no other project or private source is used.
