# Exact-byte consistency review of the coarse-container note

## Verdict and artifact identity

**PASS for ordinary mathematics and consistency with the independent challenge.** No corrective edit is requested. This is not a Lean compilation, kernel, or target-acceptance verdict.

The entire frozen note `resume2-counting/COARSE_CONTAINERS.md` was read, including its mathematical body, limitations, and proposed formalization dependencies.

- SHA-256: `3f6491ea31280aadfb13eadf63c4d9019eed51c6fbd4199947fdf20d5e13fef1`
- Git blob: `ddcec661a70414a1c535eeb92bc90028a862fa4c`
- Size: 21,820 bytes; 297 lines.

The comparison baseline was `COARSE_CONTAINER_REVIEW.md`, SHA-256 `dcd4a78db7de0ac9b61953b0868f06236dc818a2aa7e2d535f02604bcb4fe5f9`. The note and challenge report were both hash-checked immediately before this review was recorded.

## Mathematical consistency findings

### Natural counting route

The note's entirely natural formulation is valid. If a finite group has order M at most `2^t`, the chain of subgroups obtained by adjoining new generators cannot have t+1 strict steps, because disjoint cosets force order at least `2^(t+1)`. Identity padding then supplies a common length-t tuple, and taking generated subgroups defines the required surjection. The trivial group and t = 0 are included.

For `q = p^d ≥ 2`, the least m satisfying `q ≤ 2^m` has m ≥ 1, `2^(m-1) ≤ q`, and d ≤ m. Thus the linear-group order is at most `2^(m²)`, and the tuple argument bounds its subgroup count by `2^(m⁴)`. The six base cases and the nonnegative-polynomial induction establish `m⁴ ≤ 64·2^(m-1) ≤ 64q`. This is consistent with, and avoids the real logarithms in, the independent challenge.

The polynomial coefficients `191,356,138,20,1` in ascending powers of u were independently recomputed from `2(u+6)^4-(u+7)^4`. All six stated integer base inequalities were independently recalculated. These arithmetic checks supplement the ordinary argument and are not Lean evidence.

### Primitive soluble affine description

The frozen note uses the last nontrivial derived subgroup D instead of a minimal normal subgroup. This is a valid alternative.

D is a nontrivial abelian characteristic subgroup. For a prime p occurring as an element order, its p-torsion subgroup is a nontrivial elementary-abelian characteristic subgroup of D, hence normal in the original group. Primitivity and faithfulness make it transitive; abelian transitivity makes it regular. The point-stabilizer split and its faithful conjugation action then yield the affine representation over the prime field. This supplies exactly the prime-power degree and soluble linear factor needed by the construction.

The actual affine family correctly includes only soluble linear subgroups. It safely permits reducible ones and uses the larger collection of all linear subgroups only for the numerical upper bound.

### Wreath embedding and labels

The note correctly chooses a minimal nonsingleton block, proves its stabilizer image primitive, and gives the explicit transporter coordinate formula. This shows why every block uses the same bottom action. Recursion is on the smaller block set, with a fixed right association.

The descriptions of the full base group, quotient, solubility, transitivity, and replacement of the top action by a container are consistent. Fixed affine models and fixed product-set labels absorb transporter and basis choices into one final conjugacy; no additional count factor is needed.

### Chain count and transfer constant

The sum/product inequality, cumulative-sum injection into subsets of `{1,...,n}`, and treatment of the empty chain at n = 1 are valid. Combining at most `2^n` chains with at most `2^(64n)` factor tuples gives `2^(65n)` containers.

The H2 application keeps transitivity on every actual block projection, applies the generator bound to the actual large-block image, and retains the existing soluble-order estimate. The labelled-conjugate factorial factor is accounted for later in the transfer, as required. The exponent calculation gives K = 73 for n ≥ 1, and the degree-zero argument follows from the local premise at zero without imposing a sign assumption on the arbitrary monotone function.

## Conditions and limits retained

The result is a cover up to permutation conjugacy by soluble transitive containers. It does not count all labelled subgroups by `2^(65n)`.

The introductory statement that only the large-orbit generator theorem remains as a deep input must be read with Section 6: the transfer still uses the previously identified soluble-order bound. The note explicitly retains that bound, and no contradiction or omission was found in the mathematical argument.

Formalization still needs the finite-group generator lemma, affine representation, wreath embedding, finite relabellings, family construction/count, and full transfer assembly. The repository-private helper names and earlier review metadata mentioned in Sections 7–8 were not re-fetched during this mathematical consistency review. Their availability is not a new compiled-dependency guarantee.

No external read, GitHub mutation, source edit, Lean execution, or novelty/closure claim was made. Both source hashes remain frozen. The original repository-provenance audit remains unchanged.
