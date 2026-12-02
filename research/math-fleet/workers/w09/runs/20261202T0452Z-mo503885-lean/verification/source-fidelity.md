# Independent source and constant audit for MO 503885

**Result.** The frozen proof establishes the affirmative answer to the entire finite-group question. Its conclusion covers every probability density on every finite group for which the unnormalized ℓ¹ defect is at most 1/10, including equality and zero. The group may be nonabelian and the subgroup may be proper or improper.

## Identified sources

| Artifact | Identifier |
| --- | --- |
| Original question by Ekene E. | https://mathoverflow.net/questions/503885/classifying-the-nature-of-idempotents-on-finite-groups |
| Registered statement formalizer | Sudharsan Rajendiran, as credited in the statement header |
| Registered statement | `statements/mo-503885.lean`, Git blob `766d846a1bee1d8243bebf7234a2685affe18723` |
| Statement SHA-256 | `42e50a7805d39863521f52d1b8581adfc6701ad1caa3d1488275ba639553c0ff` |
| Frozen solution | `proofs/mo-503885.lean`, Git blob `6182ecee0a8841732843a756b59befad1ba12d0e` |
| Solution SHA-256 | `ff236abdeed6301c822a4e32f252d0c59bfa187d248f7504b77618faa41577a4`, 35,343 bytes, 862 lines |

I compared the bytes of the locally compiled statement with the statement obtained from the canonical repository. Their hashes agree. I read the original question and checked the following five points against the proof source.

1. The source quantifies over a finite group and a probability measure. The registration takes arbitrary `G : Type` with `Group G` and `Fintype G`, then arbitrary real densities with the two usual conditions of pointwise nonnegativity and total mass one. Finiteness allows every probability measure in the question to be represented by its point masses.
2. The convolution at g uses the sum over x of μ(x)μ(x⁻¹g). The defect is the sum of absolute values of the difference from μ. The helper for total variation divides that sum by two, and symmetry of the absolute value permits the signed difference to be reversed. The code converts the inclusive ℓ¹ bound 1/10 to the inclusive total-variation bound 1/20.
3. The low-overlap profile defines the subgroup, including its identity, inverse, and multiplication laws. The subgroup is selected from the actual input via the quantile, the overlap energy, and the gap. The construction assumes neither a preexisting approximate subgroup nor commutativity, symmetry of μ, conjugation invariance, full support, or a bound on group order.
4. For β the clipped-off mass and γ the clipped-density spread, the proof gives β≤3/20 and β/3+(2/3−β)γ≤ε, where ε denotes the total-variation defect. If P is the sum of f times the profile deficit and h is the threshold, the energy estimate gives hP≤γ+20ε/17. Since 2/3−β≥4/9, these yield β+(4/3)hP≤(3+80/51)ε=(233/51)ε. The Haar comparison uses this weighted estimate. The final proof uses 233/51≤5 and restores the factor of two on both sides. This does not divide by ε, so the exact idempotent case is included.
5. The conclusion uses the very same subgroup H in its indicator and cardinal. It is the sum of |μ(g)−1_H(g)/|H|| over the original finite group. The output is existential in H with no group-dependent error constant.

## Dependency and declaration review

The only import in the frozen solution is `OMAStatements.S_mo_503885`. This registered module imports Mathlib. Every local mathematical helper is supplied in the frozen file. The submission contains no second definition of the official convolution, ℓ¹ norm, uniform law, or main claim. The registered declaration is referenced only in the type of `OMA.solution` via `type_of%`. Its body constructs the witness from the hypotheses. The submission contains no placeholder, new axiom, unsafe declaration, native decision procedure, checker-option change, or evaluation directive. I checked these items independently of the assembly script.

The checked coefficient 233/51 is sufficient for the posted factor five. The separate research note's strengthened factor 7/2 uses another argument, which is outside this frozen source.

## Independent expanded proposition

I also compared the separately compiled guard, SHA-256 `101b83909849c97ab9f47761af33cb3a6f7b420022c6ee68b1c4f346a5461e5a`, to the source question. Its entire assertion uses explicit sums with group multiplication and inversion for the defect, and subgroup membership and cardinality for the output. It imports the compiled frozen proof and closes by `exact OMA.solution`. The independent guard passed the pinned Lean 4.33.1 kernel with warnings treated as errors. I inspected its source and the actual axiom-report output. Both `OMA.solution` and the expanded guard use only `propext`, `Classical.choice`, and `Quot.sound`. In particular the registered statement's own placeholder does not occur in the proof dependencies.
