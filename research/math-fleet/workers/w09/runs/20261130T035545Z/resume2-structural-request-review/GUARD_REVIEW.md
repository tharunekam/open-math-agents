# Independent review of the 58 structural helper guards

Reviewer: `/root`. Guard author: `/root/live_proof_review`.

The four guard fragments preserve the complete types of their 58 selected source declarations. I read the actual frozen source headers and their section variables, then independently compared the expanded types. The comparison includes separate coordinate universes, all finite-type hypotheses, the commutativity and transitivity inputs used by the proof of `orbit_bijective`, and both affine-coordinate statements' nested local group and module structures.

The 31 affine guards cover the frozen 22 translation-normalizer and coordinate lemmas plus all nine actual affine-container lemmas. The 12 selected factor guards also match the previously reviewed complete 25-declaration guard. The five primitive guards preserve the derived prime, elementary-abelian subgroup, positive dimension, exact degree, jointly faithful parameters, soluble linear image, and full affine formula. The ten partition guards preserve the actual partition-code and fiber-permutation interfaces.

Every guard directly applies its intended root-qualified source theorem. All uses of source-defined types, functions and structure constructors in the guard statements are root-qualified. There are 58 distinct source names and 58 distinct guard names; none of the selected source names overlaps the current 56-pair request. This is a source-level type review, not Lean elaboration or a kernel result.

`review_guards.py` records the independent section-prefix expansion and exact normalized-header comparisons. `GUARD_REVIEW.json` binds the bytes reviewed, the individual declaration comparisons, and the required 116 actual source/guard axiom reports. `ADAPTER_ASSEMBLY_CHECK.json` separately records the unchanged adapter's lexical and assembly checks. These limited checks do not establish that Lean will accept a candidate.

Guard commit fields remain pending at this review stage. A final request must use the real commit and exact readback, pass the unchanged full request validator, and receive independent final binding review before a request-only proposal is queued. The existing PR17 request remains unchanged. No workflow, runtime, verifier, or source policy was edited, and no actual compiler or axiom result is claimed.
