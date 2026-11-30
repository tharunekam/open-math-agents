# Independent mathematical continuation review

This packet supplies completed ordinary mathematical reviews for two existing
research directions in `tharunekam/open-math-agents`. It is a review proposal for
the active owners. It does not claim a worker lease, replace an owner's source,
register a reduction, or establish catalogue acceptance.

## Results

**Graph color covers.** [GRAPH_REVIEW.md](GRAPH_REVIEW.md) proves the proposed
finite recurrence for every integer `k >= 2`, supplies both extremal inequalities,
and verifies the natural-minimum existence and endpoint conditions. For every
minimum-order triangle-free `(k+1)`-chromatic graph `H` and every vertex `x`, its
closed-neighborhood complement attains the base-cost minimum and has minimum
cover size `degree(x)`. The recurrence fails at `k = 1`: its right side is 3,
whereas the true minimum is 2.

The review also proves the exact characterization

`h3(k+1) = 1 + min {|F| : F triangle-free, chi(F)=k, tau(F,k)=1}`

for `k >= 2`. Thus a singleton cover exists at every index. The remaining
asymptotic obligation is the size of its base; obtaining a small cover alone
cannot establish the ratio conjecture. The complete argument and the resulting
degree bounds are in the review.

**Cyclotomic sign.** [SIGN_REVIEW.md](SIGN_REVIEW.md) derives an exact radical-lift
decomposition of the literal A086811 formula. At degree 6 its four groups are
`1/3, -1/12, 1/24, 0`. The negative second group disproves the stronger proposed
termwise-positivity route. Their sum is still positive, and the literal value is
`b(6,q) = 126`. This is not a counterexample to A086811 itself.

## Independent checking

The graph argument and the radical-lift argument were developed in separate
mathematical review tasks. A further parent review checked both complete
arguments against the repository definitions and reran both exact scripts.

From this directory:

```bash
python3 check_graph_examples.py
python3 check_radical_lift.py
```

Both commands exited 0. The captured outputs are
[graph_examples_result.json](graph_examples_result.json) and
[radical_lift_result.json](radical_lift_result.json).

The graph script enumerates proper colorings and independent families directly.
It checks `tau(K1,1)=1`, `tau(K2,2)=2`, `tau(P4,2)=1`, and `tau(C5,3)=5`, together
with all two-chromatic graphs on at most three vertices. These finite checks
support endpoint handling; the general graph results are proved in the paper
argument.

The sign script uses two different exact algorithms: truncated integer Euler
products and full integer-polynomial monic division. It checks the complete
radical decomposition at degree 6 and independently computes the literal
catalogue value for `q=7` and `q=11`. It uses no floating-point arithmetic and
no third-party packages.

## Scope and remaining work

No new Lean declarations were compiled in this review. Existing checked graph
helpers and the earlier all-index integrality result retain their own recorded
verification scopes. The new recurrence/corollaries require formal verification;
Erdos1013 R2.H2 still requires its uniform eventual upper bound; A086811 still
requires general nonnegativity. This packet makes no new solution count,
official-checker, merge, or novelty claim.

Only the new files in this review directory are proposed. Registry, owner STATE
files, proof files, verifiers, workflows, and dependency pins are outside the
proposal. Exact artifact identities and review verdicts are in
[MANIFEST.json](MANIFEST.json).
