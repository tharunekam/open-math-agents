# Independent source review of Erdős 1013 part ii, R2.H1

The candidate passes mathematical source review for the exact conditional theorem. Its SHA-256 is `c0262de13ca69107971524225a685e22ae26ee4e72c307e6767b8fb458acb5a3`. Lean elaboration, transitive axiom inspection and the official checker remain pending.

## Target and dependency binding

The candidate imports the R2 module and declares `OMA.solution : OMA.R_Erdos1013_erdos_1013_parts_ii_R2.H1`. The pinned reduction defines H1 as an implication from the one-sided eventual bound to convergence of the successive ratio to 1. The description of the reduction also discusses vertex-critical strict monotonicity. That stronger inequality is absent from the formal proposition.

I recomputed SHA-256 and Git blob IDs for all six supplied dependency files. I compared the three copied helper types with the lower-H2, lower-H3 and upper-H2 definitions in the sibling reductions. Each matches modulo whitespace. Their proof bodies and the truncation helper block each occur verbatim in the candidate. The candidate's only direct references to mathematical declarations in the original problem namespace are `Erdos1013.h3` and `Erdos1013.h3_le`. The reduction's parent theorem and original conjecture are not invoked by the candidate. A token scan also found no explicit `sorry`, `admit`, `axiom` or `native_decide`. These observations concern source-level dependencies. The compiled proof's axiom closure remains unverified.

## Graph argument

For positive k, a triangle-free graph of chromatic number k exists. The singleton edgeless graph handles k = 1. For k at least 2 the proof obtains a finite graph with clique number 2 and chromatic number k. Any triangle would contradict the clique-number bound. A least-order witness then gives k ≤ h₃(k), since the chromatic number is bounded by its number of vertices.

At n = h₃(k + 1), a triangle-free witness has chromatic number k + 1. The attainable chromatic numbers on n vertices therefore have supremum at least k. The truncation argument chooses a triangle-free graph attaining this supremum and adds incident edges one vertex at a time. The chromatic number starts at most 1 and increases by at most 1 each step. Its first value at least k equals k, including the initial-index case. This gives h₃(k) ≤ h₃(k + 1) for k ≥ 1.

## Limit argument and remaining problem

For any ε > 0 choose a natural m > 1/ε. Then m ≥ 1 and mε > 1. Apply the hypothesis for this m and take k ≥ max(K, 1). The denominator h₃(k) is positive because h₃(k) ≥ k ≥ 1. Put q = h₃(k + 1)/h₃(k). Weak monotonicity gives q ≥ 1, and the assumed integer upper bound gives mq ≤ m + 1. If the distance from q to 1 were at least ε, then mε ≤ m(q − 1) ≤ 1, a contradiction. No value or division at k = 0 enters the tail argument.

The proof therefore establishes the H1 implication at the mathematical level. An unconditional resolution along this reduction still requires the eventual bound R2.H2. The review used the same-repository source snapshots supplied for the candidate.
