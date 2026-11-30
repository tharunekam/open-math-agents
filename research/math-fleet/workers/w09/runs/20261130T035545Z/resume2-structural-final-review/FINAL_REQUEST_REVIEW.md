# Independent final binding review: structural 58-pair helper batch

## Verdict and scope

**Pass: exact immutable content binding, unchanged-adapter schema, content identity, source/guard policy, declared limits, and assembled audit inputs. No request correction is needed.**

This review binds the final request at `resume2-structural-request/request.json`:

- SHA-256: `c7460606bc59377efcd0c474114095d6262da53cf8c68ebf142b1f0f65e9be2e`.
- Size: 14,497 bytes.
- Verification key: `20644fa65c9f3def55ad9ec1b3363be12af7f263db45ee680f229582f3761752`.
- Repository: `tharunekam/open-math-agents`.
- Purpose: `kernel_helper`.
- Four helpers, 58 selected source/guard pairs, 116 distinct required actual axiom-report names.

The guard author is `/root/live_proof_review`; `/root` independently reviewed all 58 full guard types and bound the final request. This final binding review was performed by `/root/repository_scope_audit`. It verifies that the exact files and names in the independently reviewed interfaces are the files and names bound by the final request. It does not claim a second full mathematical review of all copied proof bodies.

No Lean compiler, kernel check, or actual axiom-report execution occurred in this review. The request has not been claimed accepted, executed, merged, or authorized by the live lane owner. The existing 56-pair request remains a separate object and was rehashed unchanged.

## Immutable input checks

All eight source/guard files were independently fetched through the GitHub connector at their exact commit and path, within the sole permitted repository. Every fetched UTF-8 byte sequence equals its local reviewed file. Its SHA-256 and computed Git blob ID equal the values in the final request.

All four guard references use the actual published commit:

`a0f0fb8a213b31c857cc00d2d20225f8f2b24dde`.

The affine source uses `f8b1198b4cd1be622540b0be4e17ca03096a87ad`; the other three sources use `daa7b35c14108e0dac345fe3196d0ed7b057dd4b`.

| Helper | Source bytes | Guard bytes | Selected pairs | Required reports |
| --- | ---: | ---: | ---: | ---: |
| AffineContainer | 22,685 | 11,748 | 31 | 62 |
| FactorizationChoiceBound | 18,283 | 4,163 | 12 | 24 |
| PrimitiveSolubleAffine | 25,968 | 3,083 | 5 | 10 |
| LabelledPartitionCount | 4,266 | 2,441 | 10 | 20 |
| Total | 71,202 | 21,435 | 58 | 116 |

Total input bytes are 92,637. `IMMUTABLE_READBACK_CHECKS.json` records every complete reference, fetched URL, byte count, SHA-256, Git blob computation, and local equality result.

The content-fetch interface does not expose the Git tree mode. Therefore this review does not independently claim that the committed inputs have mode `100644`. The unchanged verifier's actual `prepare` phase requires precisely that nonexecutable regular-file mode, as well as the exact path, blob, hash, size, encoding, and content properties, before it compiles anything. This remaining runtime check is recorded explicitly rather than simulated as an observed Git-tree check.

## Exact schema, identity, and limits

The independently fetched deployed adapter is byte-identical to the previously reviewed snapshot. Its actual `validate_request`, `verification_key`, source/guard policy, and `assembled_bytes` functions were invoked locally without invoking Git, Lean, or the adapter's execution entry point.

The final request passes the exact schema, including:

- Exactly the supported top-level, helper, reference, and declaration fields; no arbitrary shell command, runtime option, code-execution field, or workflow change is carried in the request.
- The fixed same-repository source identity and `kernel_helper` purpose.
- Full 40-character immutable commit and Git blob IDs and 64-character SHA-256 values.
- Canonical ASCII Lean paths within the allowed worker-directory prefix, without traversal components.
- Separate source and guard paths and byte identities.
- Valid, distinct helper IDs and canonical declaration names.
- Four helpers against the maximum of four; per-helper pair counts 31, 12, 5, and 10 against the maximum of 32; total 58 against the maximum of 64.
- Request size 14,497 against 32,768 bytes; each source below 262,144 bytes; each guard below 65,536 bytes; combined inputs 92,637 against 1,048,576 bytes.

All 58 selected source names are unique across the batch. All 116 source and guard report names are also unique across the batch, and their exact order agrees with `EXPECTED_AXIOM_NAMES.json`.

The content verification key was recomputed from the exact paths, source/guard SHA-256 values, declaration lists, and fixed dependency pins. It equals the coordinator's final key. As designed, this key does not use the display labels or commit fields to manufacture a different content identity. Immutable existence was checked separately through the eight exact-commit fetches.

The unchanged source/guard lexical policy passes for each helper. It checks permitted imports, root-qualified selected source references, and forbidden tokens. This is a bounded source policy, not a hostile-code sandbox or a substitute for Lean elaboration.

## Guard review and source-review provenance

The full-type guard review is bound at:

`resume2-structural-request-review/GUARD_REVIEW.json`

SHA-256 `d11dbd129abb2c5006cb2971885be3c558acbb82970da55d1f0a557f5ae0c3be`.

Its reviewer is `/root`, independently of guard author `/root/live_proof_review`. All 58 ordered source/guard pairs in the final request exactly match its checked pairs. Its source and guard hashes, Git blob IDs, and byte counts match the final bound files. The recorded full-header comparison includes section binders, independent universes, proof-used commutativity and transitivity parameters, nested `letI` structures, and direct root-qualified source applications.

The earlier adapter-assembly review is likewise unchanged at SHA-256 `b4c4019be41f2cdd9af9a9f9eebb2f2e5b9dc464dd6db3a49eaf65d1ec50f87e`. This final reviewer independently repeated the assembly, rather than treating that earlier result as the only evidence.

The four source-review records named by the preparation packet were independently rehashed. Each exact reviewed record contains the final source SHA-256 and matches its pinned review identity:

| Source review | Review SHA-256 |
| --- | --- |
| Affine-container review | `c37cbaef43037245683bcfd99492edd909e1f492342e3796f121fdedd0a4a62e` |
| Dependent-family/factor review | `2075cbe2fef326e0d6903a5d10bb8036d8186e9735db066c56c664077ad3ad12` |
| Primitive-affine review | `e978cb8e953663d7e3216c01018b2244b99b44b29f99514f3af0d413603bae18` |
| Labelled-partition review | `199c7724a3c347447f60c7b42e9717de93e0c3f8b5fb31025241026add7179de` |

Those records are ordinary mathematics/source reviews, including their documented targeted corrections. They do not provide prior compiler or axiom acceptance for the bound sources.

## Assembly and actual-report requirements

For each helper, the exact compiled candidate would consist of the full source, the separate guard, and the adapter-generated `#print axioms _root_.…` commands for every selected source and guard name. This reviewer independently recomputed that byte sequence and the audit suffix.

| Helper | Assembled bytes | Assembled SHA-256 |
| --- | ---: | --- |
| AffineContainer | 39,404 | `393a752027ddc3381fc3f3753acef8a940e9a92d44c48b8bfa4e87a211210cf9` |
| FactorizationChoiceBound | 24,426 | `3d20d07f4d5729a28a82a8fd3b370ce16d75d45b41306d98747ac6d1d490d9a1` |
| PrimitiveSolubleAffine | 29,972 | `6068ff8ab564a0a5058623ba956ae8cf687495674171cd3f1740f0b753e5caa4` |
| LabelledPartitionCount | 8,383 | `140202e96045c746640d071ee43c2c1edc9e2f10b02dc7278ac2876181b1b309` |

Every value matches the final preflight and the earlier independent assembly review. The 116 names are required output identities, not observed reports. Actual CI must compile the entire bodies and produce and validate the corresponding reports under the existing axiom policy.

## Separation from the current 56-pair request

The current request at `resume2-container-request/request.json` still has SHA-256:

`4ac503295b4aa3c91bc66b24b78b1046ff3cb69acd6f55a161ae50a0b6e43999`.

The intersection of its selected source names with the new batch's selected source names is empty. This statement concerns selected audit interfaces. It does not pretend that source dependency bodies are disjoint:

- The factorization-choice source still contains the 13 chain theorems selected in the current batch, while this new guard selects its six dependent-family and six composition interfaces.
- The primitive-affine source preserves the translation-normalizer base, while those 22 base interfaces are selected once through AffineContainer in this new batch.

The complete proof bodies remain in each compiled source unit. No previous pending batch is claimed accepted in order to justify this selection, and the new batch does not replace or mutate the old one. The newer canonical-affine, block-coordinate, minimal-block, and recursive-family candidates are not added to this request.

## Deployed verifier, publication contract, and remaining gates

The reviewer independently observed w10 at commit:

`5a3cc8cda0e20156416a12fe9af58b5c9c5ecc02`.

At that exact commit:

- `research/math-fleet/helper-verifier/verify.py` has unchanged Git blob `d53a17bf75a46212c8b9df658bfbea31e96bc28f` and SHA-256 `e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf`.
- `.github/workflows/math-fleet-helper.yml` has unchanged Git blob `4bc9b37dcad76f7f7b7222e01c9d847cc67b28a2`.

Only the existing runtime files in the same repository were fetched. The existing workflow's fixed public dependency repositories and pinned commits remain unchanged; this request adds no cross-project or private source input. This reviewer did not access those dependency repositories.

This observed head is a snapshot, not permission to overwrite a live lane owner's work. A later proposal should change only `research/math-fleet/helper-verifier/request.json`, preserve the live owner and active request until owner-coordinated merge, and use the refreshed w10 base. The existing event validator requires a single nonmerge commit whose parent equals the push's `before` commit; a request-only squash merge can satisfy that contract. No future commit/event or live-owner authorization has been validated here.

The actual Git-tree mode checks, event validation, dependency/runtime checks, compilation, and actual axiom validation remain the existing CI gates. No gate was disabled or replaced, and no dispatch was performed.

The preparation README, preparation manifests, and template intentionally remain historical snapshots with null guard references. The final request and `FINAL_PREFLIGHT.json` supersede their pending-binding status. The coordinator plans a separate final manifest and final publication note after this review, so they can bind the review artifacts without a circular hash dependency. This final review is already bound to the exact request and all eight immutable inputs; it does not claim to have checked a final manifest that has not yet been created.

## Review outputs and non-mutation statement

The complete machine-readable evidence is in `FINAL_STATIC_CHECKS.json`, `IMMUTABLE_READBACK_CHECKS.json`, and `DEPLOYED_ADAPTER_CHECK.json`, together with this review and its JSON summary. The source-only preliminary fetch record is retained as `SOURCE_READBACK_CHECK.json`.

This reviewer wrote only review/evidence files in `resume2-structural-final-review`. No source, guard, request, workflow, branch, pull request, owner state, or remote communication was changed. No compilation or acceptance claim is made.
