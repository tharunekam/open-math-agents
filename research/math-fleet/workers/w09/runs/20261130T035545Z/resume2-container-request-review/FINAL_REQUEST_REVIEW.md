# Independent final review: four-helper request

## Verdict

**Pass exact request, immutable input, full-type provenance, unchanged-adapter preflight, and final-manifest review.** No correction is requested. The reviewed request is ready for a request-only proposal after the coordinator checks the current w10 owner, branch tip, active request, and queue.

This review does not claim compilation, kernel verification, actual axiom reports, a merge, or acceptance of a catalogue target. The current status of earlier proposals was not assumed or polled by this reviewer.

## Exact deliverable

- Repository: `tharunekam/open-math-agents`.
- Request path: `resume2-container-request/request.json`.
- Request SHA-256: `4ac503295b4aa3c91bc66b24b78b1046ff3cb69acd6f55a161ae50a0b6e43999`.
- Request Git blob: `fb73be46701d173321e7fa83b2fa36761e69f647`.
- Request size: 14,516 bytes, below the 32,768-byte limit.
- Verification key: `95af2b667e252a69f2a12294c4fb9b934e823ffbc889c22ef349fe32e75d2dc3`.
- Final manifest SHA-256: `9e6ef12c2ad470130e2cc6497517df576e80a8b99a5cabf1cc434a95cf4f677f`; all 26 listed file entries were independently verified.

The final README clearly distinguishes the immutable bound request from the preserved historical preparation metadata. The historical null guard references are not present in the actual request.

## All eight immutable inputs independently checked

The reviewer fetched each source and guard from its exact same-repository commit and path, independently of the request preparer. Every fetched byte sequence matches the reviewed local content, requested SHA-256, observed Git blob, and independently computed Git blob.

| Helper | Source commit | Guard commit | Pairs | Actual reports required |
| --- | --- | --- | ---: | ---: |
| Kernel lifts | `18f3b8c2fa36fcb7fb6352e7424ca46ced77fd11` | `533b4209d0714ed1e5c212ff5124387b229ccc7b` | 12 | 24 |
| Linear subgroup bundle | `b7487bb8baef2445763bf9302d3f9f1dc8d76d9e` | `c0b5570db5ac4f97a8dccfe91f78fdde5d47e420` | 26 | 52 |
| Factorization chains | `b7487bb8baef2445763bf9302d3f9f1dc8d76d9e` | `c0b5570db5ac4f97a8dccfe91f78fdde5d47e420` | 13 | 26 |
| Exponent arithmetic | `b7487bb8baef2445763bf9302d3f9f1dc8d76d9e` | `c0b5570db5ac4f97a8dccfe91f78fdde5d47e420` | 5 | 10 |
| **Total** | | | **56** | **112** |

The eight inputs total 64,294 bytes. Every source is below 262,144 bytes, every guard is below 65,536 bytes, and the aggregate is below 1,048,576 bytes. The batch has four helpers, at most 26 pairs in a helper, and 56 pairs overall, satisfying the existing limits of four, 32, and 64 respectively.

The chain source has fourteen theorem bodies but thirteen public declarations. Its private arithmetic support lemma is covered transitively through the public sum/product theorem. The linear bundle already includes the exact generator and arithmetic source bodies; no duplicate standalone generator or arithmetic helper was added.

## Declaration and type-review binding

The kernel helper's complete source/guard reference and declaration object is identical to the corresponding object in the independently reviewed earlier request. Its twelve full interfaces retain the existing guard review.

The 26 linear and five exponent interfaces match the independently reviewed guard declaration lists and exact source/guard hashes. Their section parameters, finite hypotheses, universe parameters, and real-exponent assumptions were explicitly compared during the prior guard review. The thirteen chain interfaces match the root's independent guard review. Custom definitions in types are root-qualified: the kernel product maps, generator prepend operation, and chain endpoint definitions refer to the reviewed source definitions.

All 56 source names and all 112 combined source/guard names are distinct. The expected-name JSON is exactly the name sequence generated from the final request. No private name, missing public theorem, extra future candidate, replacement definition, or hidden additional hypothesis was introduced during binding.

## Actual unchanged-adapter preflight

After filesystem access resumed, the reviewer independently ran the existing Python adapter's `validate_request`, `verify_blob`, `check_source_policy`, `assembled_bytes`, `input_entry`, `verification_key`, and `verify_provenance` functions against the exact final request and independently fetched inputs. All checks passed. This is a local static/provenance preflight, not the workflow event validator or a compiler invocation.

The four complete assembled Lean files and four generated audit suffix files match the adapter's exact output. Their assembled hashes are:

| Helper | Assembled SHA-256 |
| --- | --- |
| Kernel lifts | `ef380d1f0fb4e0362d9253384bf190ff03055f0e7da93c6cfc916f4cda0d90b7` |
| Linear subgroup bundle | `8099576d7363806d871395f6549a386ae643d64ff931b9451c548896e5ec3b57` |
| Factorization chains | `78c70d432fc6f8c9075e4a8a556479d276724a7652d2a378a4c9f59fece29adf` |
| Exponent arithmetic | `89a998fefd2ee7101403754ffd23532ccaa7513ba2573e2159313ff82487c3c2` |

The adapter and workflow were also independently fetched from same-repository w10 commit `4b975a949271ed3f354c75fb25891e224b587d54` and are byte-for-byte unchanged from the reviewed deployment. The adapter SHA-256 is `e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf`; the workflow SHA-256 is `1119fcb0d5ad50b13c6bba44db934475b13ef75126750b830930223e2584072f`.

The strict request schema contains no command, runtime-selection, dependency-selection, workflow, policy, or additional-repository fields. All eight requested files belong to the sole authorized repository's canonical worker directory. Existing public runtime dependency pins and the allowed axiom set `propext`, `Classical.choice`, `Quot.sound` are unchanged. The reviewer did not browse any dependency repository or another workspace.

## Remaining execution gates

Only `research/math-fleet/helper-verifier/request.json` belongs in a proposed w10 branch diff. The coordinator must first refresh live ownership, the current tip, active request, queue, and earlier proposal states, and decide whether consolidation is still appropriate. Any owner-coordinated squash must create one nonmerge commit whose sole parent equals the actual push-before value. A normal two-parent merge does not meet the adapter's contract.

Remote file mode was not supplied by the file-content reader. The existing adapter must still enforce actual tree mode 100644 as well as exact path and content identities. The real workflow event and parent relationship have not been fabricated or preapproved by this static review.

CI must compile the exact four assembled files and obtain exactly one actual axiom report for each of the 112 named declarations. Expected audit commands and declaration names are not substitutes for observed reports. Any compiler failure, changed input, changed adapter/runtime pin, or unexpected axiom must be evaluated before a formal-verification claim.

## Scope and persistence

The temporary workspace startup/storage error did not change any reviewed source, guard, or request. No duplicate snapshot was deleted. Once execution resumed with the coordinator's working-directory setting, the final request was read from disk and the full Python-adapter preflight was rerun successfully; an incomplete in-memory reconstruction was not used as final evidence.

This independent review changes only its own review artifacts. The preparer's final packet and earlier helper packets remain unchanged. No GitHub mutation, workflow dispatch, runtime installation, or external message was performed by this reviewer.
