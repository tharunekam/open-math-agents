# Container order CI candidate, version 2

This is a separate candidate built from the immutable original `ContainerOrder.lean` at SHA-256 `4349807139c40fa744a7fa34eba4d6c1f7dab095a2827a531e3f6329d2c163ae`. The new source is `ced0c85293037deda795f4893ae1db2ecc525c99e78804e5d4cdbcd6d8ab0709`, 199,311 bytes. It retains the full affine, wreath, primitive and transitive coverage, labelled orbit, and actual group-order dependency chain.

Exactly one normalized embedded linear helper body is replaced by repaired `52714416…`, including the exact repaired generator `13e71b20…` and its provenance comment. Exactly one embedded factorization-chain body is replaced by repaired `919c815c…`. These contribute precisely three explicit-target `Subgroup.closure_le` applications and the single chain projection type annotation already documented and independently reviewed in the respective repair packets. No additional failing `Subgroup.closure_le.mpr` site occurs elsewhere in this bundle.

`SOURCE_CHECK.json` binds every full old/new hash, normalized body hash, and byte count. Reversing the two whole-body substitutions reproduces every original byte. All 270 public and 8 private theorem headers are unchanged. The six arithmetic and twelve actual group-order theorem bodies are byte-preserved. `CHANGES.patch` lists all differences. The original source is unchanged.

The source passes the unchanged adapter's lexical policy and is below its 262,144-byte source cap. The separate `resume2-container-order-request` packet supplies 18 explicit type guards and all 36 required source/guard axiom-print names. That packet is a local proposal with no invented immutable commit refs or final request. It does not alter any existing request or verifier.

No new compiler, kernel, or actual axiom result is claimed. This candidate propagates only the concrete minimal repairs justified by the failed first hosted run and pinned API evidence; the broader previously source-reviewed dependency chain still needs hosted compilation.
