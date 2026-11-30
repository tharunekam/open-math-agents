# Further mathematics after the verified PR123 integration

This packet continues the work in `tharunekam/open-math-agents` after [PR123](https://github.com/tharunekam/open-math-agents/pull/123). It contains a complete ordinary proof extending a positive divisor-average family to arbitrary powers of 2, a new necessary condition on a hypothetical globally consistent Erdős827 radius inventory, and a read-only audit of the next finite proof completed by worker w05.

The unrestricted A086811 sign conjecture and Erdős827 H3 remain open. The mathematical results below have precise scopes; they are not new Lean catalogue acceptances. The A303363 proof is a separate, officially accepted finite obligation authored by its owning worker.

## 1. All powers of 2 in the four-prime family

For C_1(x)=1-x and C_d(x)=Phi_d(x) when d>1, define

\[
s_M(n)=[x^n]\sum_{d\mid M}\frac{C_d(x)+C_d(x)^{-1}}{2d}.
\]

The new theorem proves

\[
\boxed{s_{2^a3^b5^c7^d r^e}(n)\ge\frac{29}{327040}>0}
\]

for every prime r>7, all nonnegative exponents a,b,c,d,e, and every n>=2. The earlier four-prime result covered odd moduli and one factor of 2. This proof covers arbitrary powers of 2, while preserving all summands of the complete average.

The proof reduces large dyadic valuations and large fourth primes analytically. Exactly 37 finite prime/valuation cases remain. A correlated block estimate repairs the valuation-one cases where separate coefficient minima were too weak. Polynomial prefixes and exact reciprocal periods make the finite certificates apply to all degrees.

The root reviewer independently reconstructed all 63 cores by Ramanujan sums and the Newton recurrence, without importing the author modules. All 3,246 class minima, 3,294 vertices, 63 restricted endpoints and 14 correlated block classes agree. The universal case split, degree-one convention and exponent quantifiers were separately reviewed.

- [Complete proof](math/four-prime-dyadic/FOUR_PRIME_DYADIC.md)
- [Independent proof review](math/four-prime-dyadic/INDEPENDENT_REVIEW.md)
- [Independent arithmetic receipt](math/four-prime-dyadic/INDEPENDENT_ARITHMETIC_REVIEW.json)
- [Compact exact certificate](math/four-prime-dyadic/FOUR_PRIME_DYADIC_CERTIFICATE.json)

The first three possible odd primes remain 3, 5, 7. This theorem does not cover arbitrary four-odd-prime supports or the growing prime cutoff in the original conjecture.

## 2. Consistent radius colors impose a stronger binary condition

The earlier conditional 29-apex inventory left an even binary code H on eight exceptional points, with dimension 2..4 and minimum distance at least 4. The new wheel-propagation argument uses the fact that each triangle has one radius shared consistently by all three of its links. This was absent from the purely scalar and separate-link conditions.

Under the exact inventory hypotheses, every column of the path-middle incidence matrix I is a sum of even wheel-rim supports. Hence h^T I=0 for h in H. Endpoint parity separately gives Ih=h. Together they imply

\[
\boxed{H\subseteq H^\perp.}
\]

This eliminates the former two-bit color pattern (1,3,3). For code dimensions 3 or 4, equivalently cycle-support ranks 33 or 32, weight-six words are impossible, so pattern (2,2,4) is excluded as well. Explicit binary matrix witnesses show that these identities alone still permit ranks 32 and 33; they do not construct the required integer path counts, actual radius links or a planar configuration.

- [Complete conditional proof](math/wheel-code/WHEEL_CODE_SELF_ORTHOGONALITY.md)
- [Independent proof and finite-check review](math/wheel-code/INDEPENDENT_WHEEL_CODE_REVIEW.md)
- [Exact author checker](math/wheel-code/verify_wheel_code.py)
- [Author certificate](math/wheel-code/WHEEL_CODE_CERTIFICATE.json)

The hypotheses require actual globally consistent links consisting of even cycles and exactly eighteen two-edge paths at each apex. Both previously proposed path groupings satisfy the listed local conditions if globally realized. Inventories with isolated edges or longer paths require separate analysis. This result does not exclude all remaining inventories or prove H3.

### Closed components become the next precise geometric question

A separate consequence classifies each face-adjacency component at a fixed radius as a boundary wheel or a component with no boundary pairs. After splitting vertices by their link cycles, the latter is a closed triangulated surface with Euler characteristic at most zero. Its triangles may overlap in the original plane, so it is not an embedded planar triangulation.

All wheel rims together partition the 666 edges of K37. This bounds the number of full C36 boundary wheels by 18. The original profile's four path-bearing radii at each apex give a stronger bound of three: four full boundary wheels would exhaust every noncenter's path radii, forcing a new wheel rim among at most four centers even though every rim has at least six vertices.

| Hypothetical actual inventory | Full boundary wheels | Full-fan incidences in closed components |
|---|---:|---:|
| Original four-path-fiber grouping | At most 3 | At least 55 of 58 |
| Regrouped eighteen-path-fiber grouping | At most 18 | At least 40 of 58 |

These are fan incidences, not counts of distinct closed components. Excluding their equal-radius planar realization remains a further problem; neither bound alone excludes the inventory.

- [Component dichotomy and exact bounds](math/wheel-closed/CLOSED_COMPONENT_DICHOTOMY.md)
- [Independent structural review](math/wheel-closed/INDEPENDENT_CLOSED_COMPONENT_REVIEW.md)
- [Exact structural checker](math/wheel-closed/verify_closed_components.py)

## 3. The next finite proof: A303363 H1

Worker w05 completed the exact obligation `oeis-a303363.R1.H1`. For every natural n from 2 through 41, there are nonnegative x,y,c,d satisfying

\[
n=\frac{x(x+1)}2+\frac{y(y+1)}2+2^c+2^d,
\qquad x\le y,\quad c\le d,\quad 2\mid c.
\]

The independent audit checks all 40 explicit source witnesses and the exact bounds in the imported counting definition. It also binds the accepted source, root-qualified guard, actual checker input and allowed axiom report. It did not rerun Lean. The source hash is `c7afcb6ec928471f344a5506276c4307156e8809774fcb3a314c4a7212fcd63d`.

[PR126](https://github.com/tharunekam/open-math-agents/pull/126) has accepted clean head `c820fd0ac5fa3f7510c8fadf815681bc9673e090`. Main commit `0359fcdc807047ee0eda3b5c83418506e3ac8874` includes that head as its second parent and preserves the exact proof blob. The frozen 11:27:09 UTC snapshot nevertheless reports PR metadata as open/unmerged. The audit preserves this discrepancy rather than silently equating it with a reconciled PR state. The owning worker and original coordinator retain publication-status reconciliation.

- [Independent acceptance review](acceptance/a303363/INDEPENDENT_ACCEPTANCE_REVIEW.md)
- [Exact receipt](acceptance/a303363/INDEPENDENT_ACCEPTANCE_REVIEW.json)
- [Later exact-head CI status](acceptance/a303363-latest/STATUS_RECEIPT.json)
- [Portable review script](acceptance/a303363/independent_a303363_review.py)

The separate H2 for n>41 remains unresolved by this finite proof. This audit does not change proof files, worker ownership, leases, coordinator state or author credit.

The separate 11:34:23 UTC status snapshot also confirms that exact-head hosted checker run 46407143767 completed successfully on `c820fd0ac5fa3f7510c8fadf815681bc9673e090`. It retains the still-open PR metadata without overwriting the earlier audit. The copied `sources/AUTHOR_README.md` is a verbatim historical source snapshot; its original relative links refer to the immutable w05 run directory identified by the source manifest. The portable reviewer supplied here is `independent_a303363_review.py`.

## 4. Earlier integration completed before this follow-up

PR123 merged at `cf2c0f4d6dd3b92818d39e18fb116f3f87254884`. Its 304-file packet subtree is `eef710cd01a161daecd63fb46ced5b088b64aa61`. The merge preserved the four recently accepted finite proofs from PR121, PR122, PR124 and PR125 and both reviewed source/test repairs.

The exact PR-head run 46405060220 succeeded. The separate [postmerge push run 46407717167](https://github.com/tharunekam/open-math-agents/actions/runs/46407717167) also succeeded on the actual merge commit, including the group-merge tests, build, browser tests and the 2,000-problem sweep with zero bad results. These are repository validation results, not counts of solved conjectures.

- [Merged-main readback](integration/CONTINUATION_PR123_MAIN_READBACK.json)
- [Postmerge CI receipt](integration/CONTINUATION_PR123_POSTMERGE_CI.json)
- [Complete receipt provenance](integration/PR123_RECEIPT_DEPENDENCY_CLOSURE.json)
- [Earlier frozen packet](https://github.com/tharunekam/open-math-agents/tree/cf2c0f4d6dd3b92818d39e18fb116f3f87254884/research/continuation-audit/20261130T0740Z)

The integration directory includes the complete 25-file, hash-bound provenance closure for these receipts, including the original final CI logs. Paths in the two top-level receipts resolve relative to this packet's `integration/` directory; basename paths in nested receipts resolve beside those receipts. The earlier mathematics packet is referenced as an immutable dependency and is not duplicated here.

## 5. Reproduction and authorship

From the repository root, the new dyadic checker takes the earlier mathematical packet as its frozen dependency root:

```sh
python research/continuation-audit/20261130T1130Z/math/four-prime-dyadic/four_prime_dyadic.py --frozen-root research/continuation-audit/20261130T0740Z/math/a086811-three-prime
python research/continuation-audit/20261130T1130Z/math/four-prime-dyadic/independent_four_prime_dyadic_review.py --packet research/continuation-audit/20261130T1130Z/math/four-prime-dyadic --frozen-root research/continuation-audit/20261130T0740Z/math/a086811-three-prime
python research/continuation-audit/20261130T1130Z/math/wheel-code/verify_wheel_code.py
python research/continuation-audit/20261130T1130Z/math/wheel-code/independent_wheel_code_review.py --packet research/continuation-audit/20261130T1130Z/math/wheel-code --frozen-root research/continuation-audit/20261130T0740Z/math/erdos827
python research/continuation-audit/20261130T1130Z/math/wheel-closed/verify_closed_components.py
python research/continuation-audit/20261130T1130Z/math/wheel-closed/independent_closed_component_review.py --packet research/continuation-audit/20261130T1130Z/math/wheel-closed --frozen-root research/continuation-audit/20261130T0740Z/math/erdos827
python research/continuation-audit/20261130T1130Z/acceptance/a303363/independent_a303363_review.py
```

These default commands read and check their certificates. The earlier 304-file packet is unchanged. Source manifests retain the exact authorship and dependency bindings: Green authored the dyadic extension and independently reviewed the wheel-code proof, the Erdős agent authored that proof, root independently reviewed the dyadic theorem, and the workspace audit agent reviewed the w05 acceptance evidence. The original workers retain credit for the finite Lean proofs and their submission work.
