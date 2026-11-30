# Direct H2 local-host matching pool

**Status: uncompiled complete attempted proof; independent source review requested.** One public declaration, `FleetH2LocalPool.local_host_pool`, has one literal guard and two axiom-print requests. No compiler, numerical test, remote mutation, or exact target claim was made by this author.

The statement retains the original C, host, D, A and guest type `Set.Icc 2 n`, with the first six H2 hypotheses written literally using the original `Nat.card` weights and `near` definition. The numerical bounds use m=pn/2 and W=dn/log(n) explicitly. Its only history-dependent inputs are the two displayed exact loss bounds at a fixed host u. No schedule or embedding is assumed.

The conclusion is a nonempty pool of exactly ceil(mu*m/2) bijections between the actual Sigma omitted-leaf tokens at u and the subtype of D(u). Every image is allowed for its original guest and avoids that guest's used set. Endpoint multiplicity is at most one and the frequency is at most the reciprocal pool size.

Balance is derived from the token total-count identity and a direct destination-subtype bijection. Each H4 and H6 positivity premise is derived from an actual token. H5 is invoked only at a member of D(u). All row/codegree/column and lost-edge counts are transported using the reviewed allowed-incidence identities. The generic residual-pool theorem then supplies the pool. Nonnegativity of W follows from a real token's fiber cap, after near side size and balance provide a token; no additional sign premise on d or log(n) is introduced.

The exact target source is selected repository `tharunekam/open-math-agents`, commit `528f38f78a24a16b211dc1bb4b27fe3e1b376221`, path `reductions/Erdos743.erdos_743.variants.almost_linear_degree.R2.H1.R1.lean`, blob `66668b714da69477fcc672afcba8906d04f32be6`, SHA256 `c48dd0360c7c6aa379fc0ce1ba091437ce5b97e0afbf563721346a3229f00328`. The full source is assembled from the frozen residual-pool and allowed-incidence bundles with only one redundant leading import removed; exact hashes are in `DEPENDENCIES.json`.

This is the local availability interface for the final schedule argument. The global work must still derive the two loss bounds from frozen loads and preserve the legal-history/potential invariants through all hosts. Actual compiler diagnostics for any dependency or this wrapper take priority; no source should be called kernel-checked before its successful guarded run.

Dependency refresh after run `46363804420`: the wrapper append and literal guard remain unchanged. The flat source now incorporates the token specialization repairs and the two-parenthesis residual proof repair. The earlier flat source is archived. The wrapper has independent source-review PASS, but the refreshed bundle still requires a successful guarded compiler run.
