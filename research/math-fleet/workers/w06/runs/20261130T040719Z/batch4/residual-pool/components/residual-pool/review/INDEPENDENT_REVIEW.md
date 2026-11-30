# Independent review: residual relation to matching pool

**PASS for the ordinary mathematics, literal statement guard, and source/assembly binding. The new composition remains uncompiled.**

The reviewed append is `ResidualLabelledMatchingPool.append.lean`, SHA-256 `ff920e45458ef7f4a88d67129bd7361bae4e003060f7e6baa86f188b27e13843`; flat source `a321a39dc59c6616b6c1bf449f05d8f546f27b7c8ba4febb9da2572e8f849710`; guard `7674f70835d925dc06cdb156529d716d866a67da56378740e43e905dc9b0ab90`; declaration map `8e58614b03bc0fcfb0ada118658c6891fd928d60e38eb3ceb62e296e6ffbcad0`.

## Mathematical audit

The residual relation is explicitly a subrelation of the fixed initial relation. Retained edges and actually deleted edges therefore partition each finite original neighborhood. Restricted column losses are subsets of the stated global column losses. These facts justify the retention inequalities without independent-deletion assumptions or recomputing pseudorandomness in the residual relation.

Every initial second-moment hypothesis is discharged on actual vertices. Different-label ordered pairs use the supplied codegree bound. Same-label pairs and diagonals are bounded by containment in the first row and its upper degree bound. Each subset label fiber is bounded by the global cap. The checked incidence estimate is applied to the original R, and the checked deletion theorem yields surviving rectangle density 13mu/16 in R prime.

The numerical margins are correct. The assumptions imply p <= 1/8 and N >= 7m/8 > 0, so a nonempty left side is derived. For K = ceil(mu*m/2), K <= 9mu*m/16 and h = mu*m/8 give K+h <= 88mu*m/128. The retained minimum degree is at least 111mu*m/128. Also (13mu/16)N >= 91mu*m/128 >= K; multiplying by the nonnegative set cardinalities converts surviving density to the exact factor-cut capacity bound.

The final pool call retains positive K, balance, the actual residual relation, both minimum degrees, and all required large cuts. It returns exactly K legal bijections, a nonempty pool, pairwise edge multiplicity at most one, and marginal at most 1/K. No factor or pool premise is assumed.

## Binding and limits

The complete expanded source statement and literal guard head are byte-identical. The flat source reconstructs exactly as a two-newline join of a single Mathlib import, the four recorded dependency bodies after removal of their leading imports, and the exact new append. The print-only guard transformation and the reviewed adapter's pure assembly/policy checks pass. Exactly one theorem/guard pair is requested.

The incidence and variance-cut dependencies were kernel-checked in run 46357744652. The parameter and factor-pool dependencies were source-reviewed and pending when this review was written. This report does not assign a kernel verdict to the new composition or supply the actual H2 leaf/history instantiation, dynamic update construction, full adaptive schedule, or final target proof. No numerical test, compiler invocation, remote mutation, or unrelated/private source access occurred.
