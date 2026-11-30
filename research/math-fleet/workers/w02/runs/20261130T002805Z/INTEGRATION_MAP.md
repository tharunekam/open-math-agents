# H2 integration map: what a local matching pool does and does not complete

## Exact source and status

Target: `Erdos743.erdos_743.variants.almost_linear_degree.R2.H1.R1.H2`.
Declaration: `OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H1_R1.H2`.

This map refers to `sources/SeedReduction.lean`, lines 52–73, Git blob
`66668b714da69477fcc672afcba8906d04f32be6`, SHA256
`c48dd0360c7c6aa379fc0ce1ba091437ce5b97e0afbf563721346a3229f00328`.
The [immutable upstream reduction](https://github.com/lefttosolve2/open-math-agents/blob/6964e14170378518bcaf9897d5b380033ae1a749/reductions/Erdos743.erdos_743.variants.almost_linear_degree.R2.H1.R1.lean)
is the source of truth. The source imports the parent R2 reduction at line 1.

Read-only integration research only. The pending exact-file PR112729 remains an eligibility blocker under the recorded live audit; this document neither develops nor authorizes a competing exact proof. Every unimplemented bridge below is labeled as an obligation rather than a checked result.

## Quantifiers that must survive integration

The original order is:
for each real μ with 0<μ≤1, choose q>0; for each 0<p<q choose d>0; then all sufficiently large n must work for every allowed C, host, D, and A satisfying the nine estimates. See lines 53–60.

Consequences:

- Constants q may depend on μ, and d may depend on μ,p. Neither may be chosen after seeing n or the particular graph data.
- The statement includes μ=1. An informal small-μ hypothesis from a paper cannot be inserted.
- C and host are arbitrary. Inside H2 one cannot use tree structure, parent embeddings, orientation of D, absence of loops, or freshness from the core. Those hypotheses belong to H1 and the later assembly theorem, not H2.
- Any eventual threshold must justify n>1, log n>0, and positive local side sizes when a positive matching-pool theorem needs them.

## The finite graph with the correct edge identity

For guest k, write O_k for the omitted-vertex subtype `{x : Fin k // x ∉ C k}`.
At host u, use the actual leaf-token type

`L_u := Σ k : S, {x : O_k // host k x = u}`

and the right type

`R_u := {y : Fin n // y ∈ D u}`.

The guest-color map takes a token to k. The initial relation is

`B_u(token,y) := y.val ∈ A (guest token)`.

A previous history H forbids guest k's already used destinations Used_H(k), so the residual relation is

`B_u^H(token,y) := y.val ∈ A (guest token) ∧ y.val ∉ Used_H(guest token)`.

Instantiate the factor helper with the finite edge type
`E_u^H := {e : L_u × R_u // B_u^H e.1 e.2}`
and the two projections. Subtype equality gives injectivity of the endpoint-pair map. This preserves every permitted token/destination pair exactly once.

**Do not collapse L_u to guest names.** Distinct omitted vertices of one guest at u are distinct demands, even though their neighborhoods coincide. Conversely, do not create multiple edge indices for one token/destination pair.

There are two different edge identities. The simple local edge is (leaf token,y). The underlying outgoing host edge is (u,y). A factor may contain several different local edges ending at y, because its degree is K; those edges belong to different alternative matchings. Only one perfect matching is chosen at host u. Its right injectivity ensures that (u,y) is used once in that round. Treating all K alternatives as simultaneous assignments would be incorrect.

## All nine original estimates and their exact roles

Put m=pn/2 and near(a,b):=|a-b|≤pb as at lines 59–60. Write M_u=|D u| and W=d n/log n.

| Source | Original estimate | Local or global use; status |
|---|---|---|
| 61 | Σ_k w(u,k)=M_u | Gives |L_u|=|R_u| after proving the sigma/fiber cardinality identity. **Unimplemented source-to-types bridge.** |
| 62 | near(M_u,m) | Gives (1-p)m≤M_u≤(1+p)m. Controls scale conversion and eventual M_u>0. **Arithmetic instantiation needed.** |
| 63 | w(u,k)≤W | Bounds same-guest exceptional token pairs and one-round damage increments. It does not itself give good same-guest codegrees. |
| 64 | For w(u,k)>0, near(|D u∩A k|,μm) | Exact initial degree of each token of guest k. A token supplies w(u,k)>0. **Cardinality translation needed.** |
| 65 | For y∈D u, near(Σ_k 1[y∈A k]w(u,k),μm) | Exact initial right degree, counting distinct leaf tokens. Also controls the final weighted sum in column-damage expectation. **Counting bridge needed.** |
| 66–67 | Distinct active guests have near(|D u∩A k∩A l|,μ²m) | Initial codegree estimate only for tokens of different guests. Combined with line 63, it can support a large-cut density theorem. **That theorem remains unproved.** |
| 68 | For u≠v, |D u∩D v|≤2p²n | Controls possible future row damage caused by one earlier host. It is not an initial local Hall condition. |
| 69 | For each guest, Σ_u w(u,k)≤pn/μ | Aggregates the row-damage expectation across earlier hosts. |
| 70 | For y∈A k, Σ_u 1[y∈D u]w(u,k)≤10p²n/μ | Aggregates the column-damage expectation across earlier hosts. Must retain the premise y∈A k. |

For distinct tokens of the same guest, the codegree is their whole common neighborhood, about μm rather than μ²m. An ordered same-guest-pair count is bounded by
Σ_k w(u,k)(w(u,k)-1)≤W M_u.
The use of this bound in a large-cut theorem and the needed asymptotic constants are unproved bridges. Counting all token pairs as though line 66 applied would be an error.

## From graph estimates to the cut criterion

The checked `HourlyFactorResearch.cut_arithmetic` does not create edge-count estimates. Its row, column, and large-cut assumptions still need to be supplied.

For one residual local graph, let its common side size be M, and suppose a history invariant guarantees every vertex lost at most B edges. Lines 64–65 would then give minimum residual degree at least δ=(1-p)μm-B, once the counting translations are established.

For S⊆L and T⊆R with s=|S|, t=|T|, and e=e(S,T), the necessary small-cut counting steps are

- e≥s(δ-(M-t));
- e≥t(δ-(M-s)).

Choose natural factor degree K and nonnegative cutoff h satisfying K+h≤δ. The checked arithmetic helper then also needs

`h<s → h<t → K*s*t ≤ M*e`.

This **large-cut lower bound is not one of the nine source hypotheses**. It must be derived from the degree/codegree information, the explicitly counted same-guest exceptions, and the history deletion bounds. For example, if an initial cut bound e_initial(S,T)≥c₀st were established, deleting at most B edges per vertex gives
e_residual≥c₀st-B min(s,t).
For s,t>h>0 this gives density at least c₀-B/h. The choices K/M≤c₀-B/h and K+h≤δ would suffice. This paragraph is an unproved integration route, not a library theorem or a chosen valid set of constants.

To match the natural cut premise of `FleetFactor.exists_factor`, take T=R\V. Use |T|=M-|V| as an exact finite-cardinality identity and cast the real inequality back to naturals:
K|S|≤K|V|+e(S,R\V).
Do not use truncated natural subtraction without its subset/cardinality justification.

A resulting K-factor and its checked simple-edge matching pool provide the conditional bound β_u=1/K_u. To obtain the useful scale β_u≤2/(μm)=4/(μpn), separately prove K_u≥μm/2 and K_u>0. The current source alone does not make those parameter choices automatic.

## The independent global scheduling obligations

At stage u, history contains assignments for every earlier host v<u. Used_H(k) is the destination set already used by guest k. A valid local pool must exist **for every history satisfying the chosen invariant**, and every member must use only the residual relation above.

Choosing any local pool member maintains immediate legality, but an arbitrary sequence can remove too many choices from future graphs. A global selection argument must preserve quantitative damage bounds until every host is processed.

The two families of losses are:

- Row loss at future host v and guest k:
  |(D v∩A k)∩Used_H(k)|.
- Column loss at future host v and destination y∈D v:
  Σ_k w(v,k)·1[y∈A k and y∈Used_H(k)].

Assume, conditionally, that each good-history pool has edge marginal at most a common β and is sampled uniformly. Then a guest k is assigned to y at host u with conditional probability at most β w(u,k), by a union bound over its actual tokens.

**Derived conditional estimates, not formalized results:**

1. A row-loss increment is at most w(u,k)≤W. Using lines 68 and 69, its sum of conditional expectations is at most
   β·2p²n·pn/μ.
   If β≤4/(μpn), this is at most 8p²n/μ².

2. A column-loss increment is at most max_k w(v,k)≤W: one local perfect matching assigns a given right vertex to at most one guest. Using line 70 and then the upper side of line 65, its summed conditional expectation is at most
   β·(10p²n/μ)·(1+p)μm.
   Under β≤4/(μpn), this is at most 20(1+p)p²n/μ, and therefore at most 25p²n/μ² when p≤1/4 and μ≤1.

These estimates only hold under the good-history marginal premise. They do not prove a good global history exists. Remaining work includes a finite history process or a deterministic averaging/potential construction, the correct treatment of first failure, increment/variance or exponential-potential bounds, and a simultaneous success bound covering all future row and column tests. The cap d n/log n is relevant to that concentration step. The positive probability or averaging margin must remain strictly sufficient after taking the union over all tests.

No independence between edges inside one perfect matching is available or needed for the above first-moment calculations. A later concentration proof must use conditional histories correctly rather than assume independent rounds with fixed pools.

## Final reconstruction of precisely the H2 conclusion

Once a successful legal schedule σ_u is available at every host, define g(k,x) by the destination of the token (k,x) in σ_host(k,x).

Required proofs:

1. Membership in D(host(k,x)) comes from the right subtype; membership in A(k) comes from residual-edge legality. This is line 72.
2. Within one guest and one host, local matching injectivity separates distinct tokens.
3. Within one guest but different hosts, chronological freshness against Used_H(k) separates destinations. This is indispensable for the embedding type in line 71.
4. If two assignments have equal hosts and equal destinations, local matching injectivity makes the tokens equal, hence the guest labels equal. This is exactly line 73.

The last implication alone does not establish the per-guest embedding. It says nothing about equal destinations at different hosts.

The existing `packing_of_leaf_assignments` at lines 137–200 consumes H2 together with separate H1 properties: core injectivity/freshness, unused host edges, and asymmetry of the oriented host relation. The source's `main` combines these at lines 202–218. A proof of H2 is one intermediate reduction obligation; a local factor/pool is a further helper.

## Primary-paper correspondence and limits

[Allen–Böttcher–Clemens–Taraz, arXiv:1906.11558v1](https://arxiv.org/html/1906.11558v1) supplies the conceptual reference: Algorithm 3 updates later matching graphs after each chosen matching; Lemma 20 bounds edge marginals for uniform selection from all perfect matchings; Claim 23 passes to guest-level marginals; Claim 24 controls damage increments and conditional expectations; Claim 22 gives simultaneous success. The final algorithmic discussion permits an alternative matching distribution with the required marginals.

A uniform subpool is therefore a candidate replacement for one local ingredient. This correspondence does not verify the source's exact quantifiers, constants, or global formalization.

## Concrete restart checkpoint

While PR112729 occupies the exact target, retain the checked factor/pool/adapter and this map as complementary research. Do not start a competing H2 file.

If development becomes eligible after a fresh exact-file/closure/claim audit:

1. First formalize the sigma/fiber cardinality and initial degree identities for L_u,R_u above. Their completion criteria are exactly lines 61,64,65 interpreted as a balanced simple finite relation.
2. Next isolate the exceptional same-guest token pairs and prove the initial large-cut density lemma with explicit constants.
3. Specify a single history invariant strong enough to feed the factor criterion on every good state; prove the two damage-increment and conditional-expectation lemmas before integrating any scheduler.
4. Only then connect arbitrary legal finite pools to the global schedule and reconstruct the embedding/cross-guest conclusions. Recheck the same exact H2 statement with the official checker once a full eligible proof exists.

This sequence preserves the remaining mathematical gap instead of renaming local helper completion as full H2 completion.
