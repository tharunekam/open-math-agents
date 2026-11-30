# Independent source review: Erdős 324 R1.H1

**Verdict: the exact candidate passes mathematical and source review. Pinned Lean compilation and an actual transitive axiom report remain pending.**

The reviewed proof is `proofs/Erdos324.erdos_324.R1.H1.lean`: 1,217 bytes, SHA256 `ac8eddae3dbe0885e0a71ffdb2909472d2433ed4b24a0434b7ea39a5b7aa4120`, Git blob `e6b5e815b2f41e1cf294c809c8a3bbceef705031`. This review reads the executable proof itself, independently of the author's prose.

The selected repository's exact reduction was fetched independently at both [main source `bd52a2fbaba43da1b990159816cfa1637ca36f15`](https://github.com/tharunekam/open-math-agents/blob/bd52a2fbaba43da1b990159816cfa1637ca36f15/reductions/Erdos324.erdos_324.R1.lean) and [checker source `e191f84ed55c2358d609a1160837cbc1397e06bd`](https://github.com/tharunekam/open-math-agents/blob/e191f84ed55c2358d609a1160837cbc1397e06bd/reductions/Erdos324.erdos_324.R1.lean). Both contain the same 2,879 bytes: Git blob `aac08aa754dd07471d0c2d1df5c4bb150d768f55`, SHA256 `b729b13851d0941c18e59b70778d5c6889f889ad22cf2788bcf626bb7dcef6b0`.

## Exact conditional statement

H1 assumes the existence of a natural `d` and integer coefficients `c : Fin d → ℤ`. For any four natural numbers satisfying `a₁ < b₁`, `a₂ < b₂`, and `a₁ ≤ a₂`, the assumed coefficient-sum injectivity says that equality of the two pair sums implies `a₁ = a₂ ∧ b₁ = b₂`.

Its conclusion is the existence of an integer polynomial whose pair sums are injective on the entire set of natural pairs `(a,b)` with `a < b`. The proof has exactly the registered type `OMA.R_Erdos324_erdos_324_R1.H1` and exactly the registered reduction import. It introduces no finite input cutoff, positivity condition on the first coordinate, restriction on `d`, or condition on the signs of the coefficients. The source-check script also compares H1's complete antecedent with the reduction's H2 definition; they coincide after whitespace normalization.

This is an unbounded conditional bridge. It supplies the implication from the proposed coefficient data to the polynomial conclusion. It does not supply the coefficient data themselves, so H2 and the parent Erdős problem remain open.

## Polynomial construction and evaluation

After obtaining `d`, `c`, and the supplied injectivity hypothesis `hc`, the proof defines

`f = ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i.1 + 1)`.

This is an integer polynomial. Every exponent is positive, so the construction has zero constant term. H1 requires only this direction of construction; no converse claim about removing a constant from an arbitrary polynomial is used.

For an arbitrary natural `n`, the proof establishes exactly

`f.eval (n : ℤ) = ∑ i : Fin d, c i * (n : ℤ) ^ (i.1 + 1)`.

The mathematical identity follows because polynomial evaluation distributes over the finite sum and evaluates `C(cᵢ) * X^(i+1)` as `cᵢ * n^(i+1)`. The candidate's `simp only` list consists of the definition of `f`, `Polynomial.eval_finsetSum`, `Polynomial.eval_C_mul`, and `Polynomial.eval_X_pow`. Thus the intended simplification is limited to the exact construction and these evaluation identities. Integer casts, exponents, coefficient indices, and addition all agree with H1's antecedent.

The author reported checking those lemma names in current official Mathlib documentation. Their declarations at the frozen Mathlib revision were not independently retrieved in this review. The actual pinned compiler must resolve the names, their types, and elaboration of the finite sum. This API uncertainty does not affect the ordinary mathematical identity, but it prevents a compilation claim before the hosted result is inspected.

## Injectivity and both order cases

The proof takes arbitrary pairs `(a₁,b₁)` and `(a₂,b₂)` in the specified set. Their membership hypotheses are explicitly changed to `a₁ < b₁` and `a₂ < b₂`. It changes the image equality to the explicit polynomial pair-sum equality and rewrites all four evaluations using the established identity.

Natural order totality gives the two required cases:

| Case | Application of the supplied hypothesis | Equality returned to the original goal |
|---|---|---|
| `a₁ ≤ a₂` | `hc a₁ b₁ a₂ b₂ hab₁ hab₂ hle heq` | `Prod.ext ha hb` |
| `a₂ ≤ a₁` | `hc a₂ b₂ a₁ b₁ hab₂ hab₁ hle heq.symm` | `Prod.ext ha.symm hb.symm` |

The reverse case swaps the entire pairs, preserves each pair's internal strict inequality, and reverses the pair-sum equality. The hypothesis then returns `a₂ = a₁` and `b₂ = b₁`; both equalities are reversed before product extensionality. The proof does not exchange entries within a pair or assume an order on the two second coordinates.

Equal first coordinates are included because the hypothesis and case split use non-strict order. Either orientation is valid in that situation. Equal pairs require no special case: the same product-extensionality argument proves the requested equality.

## Empty coefficient tuple

The proof does not assume `d > 0`. At `d = 0`, `Fin d` is empty, so both the synthesized polynomial and every coefficient sum are zero. Finite-sum evaluation still has the required value, and the same conditional proof uses the supplied `hc`.

Such an injectivity hypothesis cannot actually be instantiated when `d = 0`: the valid pairs `(0,1)` and `(0,2)` have equal zero sums, while its asserted conclusion would force `1 = 2`. The candidate neither asserts nor constructs that impossible premise. Its uniform implication is valid for the empty tuple as well as for every other supplied tuple.

## Dependencies and acceptance boundary

The executable proof does not reference the imported parent conjecture `Erdos324.erdos_324`, reduction `main`, or H2. Its only declaration is `OMA.solution`; there are no `sorry`, `admit`, new axioms, unsafe declarations, native computation bypasses, custom elaborators, or command execution. The `classical` invocation is a standard proof facility, whose actual transitive axiom contribution must be read from the compiled theorem's report.

`REVIEW.json` binds this reasoning to the precise proof and independently fetched reduction. `review_erdos324.py` rechecks immutable hashes, exact import/type, the critical source structure, and adapter substitutions. Those source checks are not a replacement for Lean's kernel. Acceptance still requires the real compiler result, the exact root-qualified H1 guard, and the complete actual axiom list.

## Independent verifier review

`VERIFIER_REVIEW.json` records a separate static pass for the adapted branch-scoped workflow and driver. The original frozen verifier was independently fetched at [commit `e7ef1b98250fda5d75b8dfbcb111e063e2d31bf8`](https://github.com/tharunekam/open-math-agents/blob/e7ef1b98250fda5d75b8dfbcb111e063e2d31bf8/research/math-fleet/verifier/verify.py) and matched blob `8a703ca39450efd0b7bb4664e7f733bd28329b31` and SHA256 `dc5fc0993d8c14ca58102f4202ea66a728d58436cc58730fa5a1b44be3d5772c`.

The new driver and workflow equal the previously reviewed A338686 versions after only target, display name, request label, path, and reduction-blob substitutions. This includes the essential parent path `reductions/Erdos324.erdos_324.R1.lean`. `WRAPPER_DIFF.patch` records the complete differences. The proof-source binding, repository/branch/event restrictions, official checker and runtime pins, exact statement guard, allowed-axiom policy, cache-before-proof ordering, evidence upload, and acceptance gate remain unchanged. The shared w01 concurrency group is intentional and unchanged.

The driver hashes whichever proof is actually pushed. A later result must therefore be compared against this review's candidate SHA256; a successful run on a different revision cannot establish acceptance of these bytes. No runtime result or remote mutation is claimed by either review.
