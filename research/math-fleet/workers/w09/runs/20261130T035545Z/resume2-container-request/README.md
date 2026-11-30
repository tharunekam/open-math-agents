# Consolidated container-helper guard preparation

This directory prepares explicit type guards and declaration metadata for a proposed batch through the existing `math-fleet-helper.yml` lane. **It does not contain a final verifier request.** The three new guard commits and their exact immutable readbacks are still required before binding one. No workflow, adapter, runtime policy, or older request packet is changed.

## Bounded batch

| Helper | Public theorem pairs | Required actual axiom reports | Source binding |
| --- | ---: | ---: | --- |
| KernelLiftCounting | 12 | 24 | Existing immutable source `18f3b8c2fa36fcb7fb6352e7424ca46ced77fd11` and guard `533b4209d0714ed1e5c212ff5124387b229ccc7b`, unchanged. |
| LinearAutomorphismSubgroupBound | 26 | 52 | Exact source at `b7487bb8baef2445763bf9302d3f9f1dc8d76d9e`; new guard pending immutable commit. |
| FactorizationChainCount | 13 | 26 | Exact source at `b7487bb8baef2445763bf9302d3f9f1dc8d76d9e`; new guard pending immutable commit. |
| BoundedOrbitExponent | 5 | 10 | Exact corrected source at `b7487bb8baef2445763bf9302d3f9f1dc8d76d9e`; new guard pending immutable commit. |
| **Total** | **56** | **112** | Four helpers; each has at most 32 pairs and the total is below 64. |

The factorization source has thirteen public theorems and one private arithmetic lemma. The private lemma is covered through the public theorems that use it; no unstable private declaration name is requested. The linear bundle contains the exact generator and arithmetic dependency bodies once each. They are not added again as separate helpers in this batch.

The new guards state full types, including group and finite-group hypotheses, independent scalar and vector universes, field/module/finite-dimensional hypotheses, and every arithmetic premise. The field-cardinality lemma has no extraneous vector-space binder, and the purely natural dyadic lemmas have no field or module binder. Custom definitions in types and all source theorem references are root-qualified.

## Files and verification status

`BATCH_INPUTS.json` is preparation metadata with three explicitly null guard commits. It is deliberately not a valid verifier request. It records exact source and guard hashes, all declaration pairs, prospective assembled hashes, and the remaining binding and live-owner gates. `EXPECTED_AXIOM_NAMES.json` lists all 112 names whose actual reports will be required; it does not contain compiler output.

`GUARD_PREFLIGHT.json` records local exact-header comparisons for the five exponent and twenty-six linear-bundle guards. The separate `FactorizationChainCount.GUARD_PREFLIGHT.json` records the chain guard author's checks. Independent reviews of the new guards are recorded separately when completed; preflight is not a substitute for those reviews or for Lean.

All three new source files were independently fetched at the listed `b7487bb8…` commit from `tharunekam/open-math-agents` and matched the local frozen bytes. The kernel-counting source and guard retain the earlier independently reviewed immutable bindings. Remote file modes have not been independently observed during this preparation; the existing CI enforces mode `100644` as well as immutable blob and SHA-256 checks.

The existing adapter's source/guard lexical policy and assembly checks pass locally for the proposed four components. No Lean compilation, kernel verification, or actual axiom audit has been performed for this preparation. There is no claim that a request was submitted, accepted, merged, or dispatched, or that the larger H2 target is complete.

## Next binding and queue steps

Finish the independent guard reviews, commit the exact new guards in the sole repository, and read back their immutable contents before creating the final canonical request. Reuse the existing immutable kernel guard. The request schema admits source refs, guard refs, and declaration names; this proposal adds no arbitrary command fields or runtime-selection fields.

Before a request-only PR or owner-coordinated merge decision, refresh the live w10 tip, owner lease, active request, and queue. Preserve the live owner and active request until that owner chooses to replace it. A final merge must satisfy the existing single-commit squash and event checks, with the refreshed w10 tip as its sole parent. The only proposed w10 change is `research/math-fleet/helper-verifier/request.json`.

The coordinator decides whether older queued proposals have already started and whether a consolidated proposal should supersede them. This preparer has not changed or closed any pull request, written any remote file, or sent any external message.
