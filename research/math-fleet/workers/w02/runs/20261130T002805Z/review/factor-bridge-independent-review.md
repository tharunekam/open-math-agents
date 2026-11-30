# Independent review: complete cut-to-matching-pool bridge

**Verdict: PASS, with helper-only scope.** Reviewer: `/root/runtime_audit`.
I authored none of the reviewed Lean sources. I inspected the complete composed proof,
its explicit statement guard, and its source composition, and independently reran
the frozen audit under the shared runtime lock.

## Exact reviewed bytes

| Artifact | SHA256 |
|---|---|
| `continuation/FactorRelationBridge.lean` | `f6cec9cdf0a1d8ff26eac1edf3dd7b5810efd4430cc8969f893784dc350286fe` |
| `verification/FactorRelationBridgeCheck.lean` | `f5a5241901ed106146ae4593b237428bb80ed0c15ea683effc9e7a0b4172b7bf` |
| `verification/bridge-guard.lean` | `e81a7ccfeb2b0cc334923dffe80ed8c118a42f614d9f4691cc5012d72c8496f7` |
| `verification/FactorRelationBridgeAudit.lean` | `0db20af222b7213f56a83044044a1e45be87bdc6aae05073f43a657d31e7210d` |

The component hashes in `verification/bridge-composition.json` all match.
Every nonblank, nonimport source line is preserved in order in the composed file.
The audit is byte-for-byte the composed file, one additional newline, then the exact guard.

## Independent verification

Executed:

```text
python verification/run_check.py verification/FactorRelationBridgeAudit.lean independent-factor-bridge-audit
```

The runner invoked the unchanged common `runtime_lock.sh` in shared mode and
`lake env lean` against the existing pinned imports. It began at
2026-11-30T00:42:29.988143Z and finished at 00:42:45.791326Z.

- Exit code: **0**.
- Log: `verification/independent-factor-bridge-audit.log`.
- Log SHA256: `36ffaa17e2b807170b6060073577d7b17c78f3187c9fdabf4c06c908ca597d72`.
- Every printed theorem audit, including the final bridge and repeated guarded audit,
  reports only `propext`, `Classical.choice`, and `Quot.sound`.
- The explicit helper statement guard references
  `_root_.FleetFactorBridge.exists_matching_pool_of_cut` and passed.
- Warnings concern unused section variables and `letI` style, not proof errors.
- No `sorry`, `sorryAx`, new axiom, `native_decide`, `unsafe`,
  `implemented_by`, or `admit` was found in the bundle/guard.

The Lean binary SHA256 matches the recorded official compiler,
`e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550`,
at Lean 4.33.1 / commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
Mathlib is `0df444a360eaa60ab8c11dca51a86af692955474`; all eight package HEADs
match its manifest. A tracked-source diff check for Mathlib and its lake/toolchain
configuration returned exit 0.

## Mathematical review

The bridge retains the full cut premise over all S,V and supplies it unchanged to
the finite indexed-edge factor criterion. The selected relation is exactly
existence of an edge index in that factor with the specified endpoints.

Both image-cardinality steps use the required endpoint-pair injectivity. On a
fixed-left fiber, equal right endpoints imply equal complete endpoint pairs and
therefore equal original edge indices. On a fixed-right fiber, the proof uses the
symmetric argument. Thus collapsing the selected indexed edges into a relation
does not lose degree. No parallel-edge multiplicity is silently discarded.

The regular-relation component proves every Hall inequality by double counting,
then uses the positive degree for cancellation. Its decomposition erases one
neighbor per row and one predecessor per column; the latter is identified by the
inverse of the selected equivalence. The remaining matchings avoid the erased
pair, establishing the required pairwise disjointness. A separate checked theorem
establishes complete coverage of the regular relation.

The nonempty-left-side assumption is used to show the family of equivalences is
injective, so its image finset has exactly k elements. The positive-degree
assumption supplies nonemptiness. Every pool edge has an original E witness, and
at most one member of the pool uses a fixed endpoint pair. The real frequency
bound uses the proved cardinality, not an assumed one.

## Scope limits and integration handoff

This proves the stated **local cut-to-pool helper**. It does not prove the cuts
from the original H2 hypotheses, provide a successful history-dependent schedule,
or establish guest injection across different hosts. It also does not assert that
the selected factor contains every original edge of E.

No current official exact-target checker was run, no PR was submitted by this
reviewer, and no upstream acceptance is claimed. The guard is for the helper's
explicit proposition, not the catalog H2 proposition.

The concrete source-to-H2 obligations are documented in
`continuation/INTEGRATION_MAP.md`, SHA256
`580f294c14ecbfcbbf3f6b6222e7435a1d989d8ee4e81d438defe8bf9608dec3`.
A local pool may be used as an ingredient only after those hypotheses and the
global schedule are separately established, and after development is eligible.
