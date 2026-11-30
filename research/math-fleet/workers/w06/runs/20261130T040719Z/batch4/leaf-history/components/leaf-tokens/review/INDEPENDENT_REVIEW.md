# Independent review: explicit H2 guest-index repair

**PASS for the exact source/guard diff and original target-domain fidelity. The repaired declarations remain pending actual compilation.**

The repaired token source has SHA-256 `5f4bb76e6045d567f2754f1fb72dfcca94e5fdee6ea95e82beeb11ca4c91e940`; repaired guard `c701885799bf093db65c6f125a609a4b56d135ef7580b58d7245d58752509da8`. The declaration map is byte-identical to the batch3 component map.

I independently read the original owned H2 target at commit `528f38f78a24a16b211dc1bb4b27fe3e1b376221`, path `reductions/Erdos743.erdos_743.variants.almost_linear_degree.R2.H1.R1.lean`, blob `66668b714da69477fcc672afcba8906d04f32be6`. It defines the guest index type as `S := Set.Icc 2 n`; the dependent sets C, host maps, available sets A, weights, and final embeddings all use `k : S`.

The actual compiler errors arose because an unannotated k was inferred as a natural from `Fin k`, then passed to functions and sigma constructors expecting that interval subtype. The repair adds `(k : Set.Icc 2 n)` at exactly three source binders: the positive-token-weight conclusion, the allowed-destination premise, and the earlier/later-host freshness premise. The same three annotations are added to the corresponding literal guard types.

The archived old source/guard hashes match the submitted component. Applying only those six substitutions reconstructs the repaired files exactly. All proof bodies, other assumptions, conclusions, and declaration names are unchanged. The explicit index domain matches the original target and existing dependent data; it does not narrow an intended all-natural guest quantifier. The earlier file was ill-typed, so this review does not describe it as an already elaborated identical theorem.

This is a bounded diagnostic repair review. It neither changes the separate HostHistory instance repair nor assigns a kernel verdict, official acceptance, or full H2 proof. No tests, compiler invocation, remote mutation, or unrelated/private source access were performed.
