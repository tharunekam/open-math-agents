# Independent review: exponent and linear-bundle type guards

## Verdict

**Pass explicit-type, source-reference, and assembly review. No correction requested.** All 31 theorem/guard pairs were independently compared with their exact source interfaces. These guard fragments are ready to be committed unchanged and then bound to real immutable references in the eventual request.

The reviewer `/root/live_proof_review` is independent of the guard author `/root/repository_scope_audit`. This review covers only the five exponent guards and twenty-six linear-bundle guards. The chain guard was authored by this reviewer and is being reviewed separately by `/root`.

No guard compilation, kernel check, or actual axiom output was obtained. This review does not approve an unbound request or authorize a workflow execution.

## Exact inputs

| Role | SHA-256 |
| --- | --- |
| Corrected exponent source | `13042841c7038cbb93e0c9095e00b519bd7ac0e0360092fda5a036ba40d0dbb9` |
| `guards/BoundedOrbitExponent.guard.lean` | `a416410b646136d4305948635b29866bbbda33739df23b2ba86064e4f6fe0115` |
| Complete linear subgroup source bundle | `020c981aaca41ce522290a8fbed4e7545e48da0ca4aea1b58e350ad58e9634d9` |
| `guards/LinearAutomorphismSubgroupBound.guard.lean` | `83320a0277f4e9530053357c187724eed3edac8a67a611f5d13df0ae84788950` |

The guard directory is `resume2-container-request/guards`. The exponent guard is 2,062 bytes, Git blob `b44c84aa405cc7cf70300712e7384508670794ef`. The linear guard is 7,924 bytes, Git blob `ad2af023480d30f2e8513e8ab768a6ba23a48b05`.

The guard author reported independent exact-content readback of both sources at same-repository commit `b7487bb8baef2445763bf9302d3f9f1dc8d76d9e`. This guard reviewer independently rehashed the corresponding local bytes and did not repeat the remote fetch. Guard commit references remain pending at this review stage.

## Full-type comparison

Each explicit theorem header was compared with its source header after expanding the source's inherited section variables. Only whitespace and the required root qualification of custom definitions were normalized. No hypotheses, conclusions, quantifiers, coercions, or endpoint conditions were removed from the comparison.

The five exponent guards preserve the degree split, the `32*k` bound, monotonicity of the real-valued error function, the actual numerical counting and power bounds, and the positive-degree hypothesis for the square-root overhead. They introduce no sign assumption on the error function or the logarithm placeholder. All casts and real-power exponents match the corrected source exactly.

The twenty-six linear-bundle guards cover every public theorem in all four source namespaces:

- Ten `FiniteGroupGeneratorBound` theorems: the first five require only a group, and the remaining five retain the finite-group hypothesis.
- Six `CoarseContainerArithmetic` theorems: their natural-number and list hypotheses are unchanged.
- Seven `LinearAutomorphismCardinality` theorems: the function-count bound retains finite vectors; the field-cardinality theorem has only its field and finite-field hypotheses; both matrix-cardinality results retain all finite and finite-dimensional hypotheses; the two purely natural arithmetic results introduce no irrelevant field or vector parameters; and the final order-bound theorem retains all exact cardinality, dimension, and dyadic hypotheses.
- Three `LinearAutomorphismSubgroupBound` composition theorems: the scalar/vector universe parameters and every field, module, finite, and finite-dimensional hypothesis are explicit. The final theorem contains no separately assumed subgroup bound.

The field-only guard correctly omits `V`, `[AddCommGroup V]`, and `[Module F V]`, which do not occur in the corresponding source theorem. The two arithmetic guards likewise omit unused section parameters. These are the actual source interfaces, rather than weakened statements or extra restrictions on how the theorems can be used.

## Names, root qualification, and audit coverage

Every guard proof is a direct application of its corresponding root-qualified source theorem. The declaration JSON files name precisely those sources and guards, in the same order as the full-type comparison. No declaration is omitted, duplicated, or mapped to a different theorem.

All four custom type-level uses of `FiniteGroupGeneratorBound.prepend` are root-qualified. There is no replacement definition, local alias, import, executable directive, or additional axiom in either fragment. Private generator support proofs remain source dependencies of the guarded public results; their transitive axioms must be included in the actual compiler reports.

The unchanged adapter assembles one source report and one guard report per pair:

| Component | Pairs | Required actual reports | Assembled SHA-256 |
| --- | ---: | ---: | --- |
| Exponent | 5 | 10 | `89a998fefd2ee7101403754ffd23532ccaa7513ba2573e2159313ff82487c3c2` |
| Linear subgroup bundle | 26 | 52 | `8099576d7363806d871395f6549a386ae643d64ff931b9451c548896e5ec3b57` |

These 62 reports are requirements, not observed output. The allowed axiom set remains the existing adapter's `propext`, `Classical.choice`, and `Quot.sound`; actual dependencies are unknown until compilation.

Both source and guard policies pass the unchanged deployed adapter, SHA-256 `e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf`. The independent assembly hashes match the guard author's preflight. The detailed 31-header comparison and declaration list bindings are recorded in `TYPE_AND_ASSEMBLY_CHECKS.json`.

## Batch and publication boundary

Together with twelve existing kernel-lift pairs and thirteen public chain pairs, these components would make a four-helper batch with 56 pairs and 112 required actual reports. The chain file has fourteen proof bodies but only thirteen public declarations; its private arithmetic helper should remain transitively audited through the public result that uses it. There is no need to alter the frozen source to expose a private declaration.

A final batch request still needs the exact immutable guard commits, final schema and byte checks, and a fresh review of the actual proposed request. Current branch ownership, coordination with earlier pending requests, and the request-only squash-merge contract remain the coordinating owner's responsibility. No new verifier, workflow, runtime, dependency selector, or repository input is introduced by these guards.

This review involved only the sole authorized repository's local source and artifacts. It changed no guard bytes, earlier helper source, earlier request packet, external application, or workflow state.
