# Bound four-helper verification request

The final request.json is bound to immutable source and guard commits in tharunekam/open-math-agents. Request SHA-256: `4ac503295b4aa3c91bc66b24b78b1046ff3cb69acd6f55a161ae50a0b6e43999`. Verification key: `95af2b667e252a69f2a12294c4fb9b934e823ffbc889c22ef349fe32e75d2dc3`.

This final record supersedes the preparation status in README.md, BATCH_INPUTS.json, and PREPARATION_MANIFEST.json. Those files remain historical preparation records, including their then-unbound guard commits. The bound packet is described by request.json, FINAL_INPUTS.json, FINAL_PREFLIGHT.json, IMMUTABLE_READBACK.json, and FINAL_MANIFEST.json.

| Helper | Public source/guard pairs | Required actual reports |
| --- | ---: | ---: |
| KernelLiftCounting | 12 | 24 |
| LinearAutomorphismSubgroupBound | 26 | 52 |
| FactorizationChainCount | 13 | 26 |
| BoundedOrbitExponent | 5 | 10 |
| **Total** | **56** | **112** |

The kernel helper retains source commit `18f3b8c2fa36fcb7fb6352e7424ca46ced77fd11` and guard commit `533b4209d0714ed1e5c212ff5124387b229ccc7b`. The other three sources use `b7487bb8baef2445763bf9302d3f9f1dc8d76d9e`, and their guards use `c0b5570db5ac4f97a8dccfe91f78fdde5d47e420`. Every reference contains a canonical worker path, full commit, Git blob ID, and SHA-256.

The unchanged adapter passes complete local request-schema, input-hash, source/guard-policy, root-reference, assembly, and local provenance-consistency checks. Its exact contents were independently confirmed unchanged at w10 commit `4b975a949271ed3f354c75fb25891e224b587d54`. The request is 14,516 bytes and the eight source/guard inputs total 64,294 bytes. Existing helper-count, declaration-count, and byte limits are satisfied.

All public interfaces have explicit full-type guards. The private factorization arithmetic lemma is covered through its public callers. The linear bundle includes the exact generator and arithmetic bodies once each. EXPECTED_AXIOM_NAMES.json names all 112 required reports, and assembled/*.audit.txt contains the adapter's future audit commands. These are expected inputs, not observed compiler output.

**No compilation, kernel verification, actual axiom audit, request acceptance, merge, or workflow dispatch is claimed.** Existing CI must still enforce exact tree paths, regular nonexecutable mode 100644, hashes, the real push event and parent relationship, all Lean types, and all actual axiom reports. Its fixed public runtime dependencies and policy are unchanged.

Only `research/math-fleet/helper-verifier/request.json` belongs in a proposed w10 PR. The coordinator must refresh the live owner, tip, active request, and queue before deciding whether to consolidate queued proposals. Preserve live ownership and the active request until the owner chooses replacement. Any eventual squash must produce one non-merge commit whose sole parent is the refreshed w10 tip and satisfy existing workflow event rules.

The packet changes no workflow or adapter and adds no command fields or runtime-selection fields. No separate future candidate is included. The preparer made no remote mutation. A separate independent reviewer checks the exact final request and manifest before coordinator submission.
