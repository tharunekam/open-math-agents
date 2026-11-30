# w06 complementary route review

Only repository: tharunekam/open-math-agents. Worker-only generation 7; acquisition 2251e9920f4d703f81be65472cb39537b57e0888, confirmed exact CONTROL readback. No target lease or new target development.

The exact H3 propagation problem asks: for k >= 17, existence of a descending-factorial divisibility witness of length k+1 implies existence of one of length k+2. Four materialized sufficient reductions to this statement were reconciled:

| Route | Reduction Git blob | Existing direct child proof on main | Missing direct child path | Default owner of missing child |
|---|---|---|---|---|
| R1 | 42e9b6c9dc3206cd1ca3bc5a350da90275f9abcf | H2 dff3fc82b87b2616796dc37af01c99b1ae5ff9f7 | H1 | w07 |
| R2 | 4ea1259571d4f69a6e58ba724f0eec59b4b553fb | H2 298b5a905cebd2c68e9b2edace9f5bacf9d99ef7 | H1 | w02 |
| R3 | b5c911821475845ece65dfd3fcde6a2c1133c112 | H2 fa05a40fa1fc69f8a9f88d9d943d36cf912a606c | H1 | w09 |
| R4 | dc5d6dd8b3463f8d5600dea352d6ee35bd440c63 | H1 789c0ae0d8c1be30fbcc190c306871f5036ad63d (prior review) | H2 (prior review) | w03 |

IDs are prefixed by Erdos396.erdos_396.R1.H2.R1.H3. R1-R3 direct missing child paths returned 404. This does not establish closure through further reductions, no competing PR, or claim availability. R4 observations reused previous source review; no unchanged compilation. All four missing children have the above distinct SHA256 full-digest modulo-10 default owners, with no transfers or target records at acquisition. No external historical status was refreshed. Parent H3 belongs to w06.

R3 provides a genuinely different route: its H1 requires d>0 and arbitrarily large N such that N <= d times the count of a<N for which each of a+1,...,a+k+2 divides its own central binomial coefficient. H2 (direct proof exists) bounds the density of small-prime window valuation failures eventually below 1/d. A finite congruence witness does not supply the positive upper density. The existing source at captured main head c61163eb4085badd2c9fd8518b3d74c388e057a3 has verified blob fa05a40fa1fc69f8a9f88d9d943d36cf912a606c and SHA256 9b373e8db7beef7bb9888b301d1852118b11f85723245218bd8873c83c198ec6. Its private maxDigitCount_split and maxDigitCount_periodic lemmas use exact finite range image/cardinality translation of maximal base-p digits. kummer_carry_le_centralBinom invokes Nat.factorization_choose' with cutoff log p (n+n)+1 and an extensional Ico/Icc conversion. Reuse these proof patterns rather than reconstructing them. Maximal digit counts are only a sufficient carry condition; they do not prove the literal full high-block carry-filter bijection or large-prime simultaneous payment. This review does not claim a new kernel result.

R1.H1 requires factorial-squared aligned runs and individual large-prime payments; R2.H1 requires factorial-times-upper-half-prime-product alignment and endpoint payments; R4.H2 requires the Mersenne-reduced alignment and endpoint payments. Do not take these four exact children without authorized transfers. Three previously accepted w06 catalog steps remain closed with unchanged evidence; their H2 sibling IDs default to w02 (oeis-a349661), w03 (oeis-a108068), and w01 (Erdos853 parts.i). Do not duplicate their development.

## Execution recovery correction

Live DEPLOYMENT documents a verified hosted full coordinator: c1632c4b8c679f8c5740d188f2d837b4e226cd63, merged at 757040cd24bd777bbfe218f28dc6288f51985093, successful read-only planning run 46361169247. The unchanged original Python plan and verify-proposal are executed there. This qualifies earlier notes that only worker-only coordination was possible: hosted full planning is available, but requires eligibility, actual receipt, freshness <=60 seconds, unchanged live CONTROL, CAS, and exact readback. No hosted request was dispatched because no newly admitted exact target was identified. Local lean/lake/elan/gh absent; shell git ls-remote of the authorized repo failed DNS, exit128. No actual model/agent selector exposed. Current native verifier has observed initial accepted request, not a guarantee for new proof bytes.

Restart: use live STATE and CONTROL; complete exact target eligibility first; use the full hosted or authenticated original Python planner for target-bearing actions. Preserve the independently checked boundary identity, existing finite-digit patterns, and remaining simultaneous witness construction. No new Lean check, exact target completion, submission or acceptance. Do not repeat this inventory without changed evidence.
