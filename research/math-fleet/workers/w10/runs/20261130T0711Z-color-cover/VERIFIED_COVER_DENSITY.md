# Verified cover-incidence and edge-density results

## Kernel-checked result

The quantitative proof batch is complete. The actual pinned Lean run
[46383885139](https://github.com/tharunekam/open-math-agents/actions/runs/46383885139)
finished with compiler exit 0 and no timeout. All 21 new theorem/guard pairs
produced their 42 exact named axiom reports, using only propext,
Classical.choice, and Quot.sound. The prior 33 checked statements remain
preserved, giving 54 distinct checked source statements with 54 full guards.

Source and guards are frozen at commit
12a45139a245feb34facd5dd148b3870cb9fbe17:

- ColorCoverDensity.lean: SHA256 f75ce6db0127ff748be55d5e25b00a6efa7d25fe0163c0337a56107d02e7906b.
- ColorCoverDensityGuards.lean: SHA256 73d09c0c8eac39d763438f87f4a99e1aa7325b24b3fb2a931015b75b0d057969.
- Request-only commit: dfe5a624d34189b99b7e46f9a1c1e0402154f66d.
- Evidence ZIP SHA256: 1dc676ec9ab9304f92337724ad1d9aed038db519a9df96693e1b74a37e36b579.
- Verification key: b143cea0a22f843a236f76d13aa456ecff5ee7bba81a6c6dbbdf28a63fcfa358.

The root and independent reviewer each verified the actual ZIP, every one
of its 16 manifest entries, exact source/guard/request/audit/assembly
bindings, full compiler invocation, all actual reports, and unchanged
before/after runtime with all nine package pins. The workflow's 28 adapter
contract tests passed. All 17 original artifact text files are retained
byte-for-byte in evidence/46383885139-kernel-checked/.

This is helper verification. It is not official catalog acceptance, an
imported catalog-h3 wrapper proof, a novelty assertion, or a solution of
Erdos1013 R2.H2.

## Mathematical statements

Write h(q) for the literal minimum order of a finite triangle-free graph
of chromatic number exactly q. The Lean statements use its full defining
infimum over graphs on Fin n.

An independent color cover of a graph G at palette q is a family (I_j)
of independent vertex sets such that, for every proper q-coloring c and
every proposed apex color a, some I_j contains a vertex of every color
other than a. Its smallest attained size is tau(G,q). Cloning these
neighborhoods and adjoining an apex produces a triangle-free graph that
cannot be colored with q colors. The preceding checked batch proves the
finite recurrence and the necessary attainment facts.

Let q=k+1 with k>0. Let G be finite and triangle-free, of order
n=h(q)+t, and let an actual independent color cover have r members.
For an independent vertex set S, let c_I(S) be the number of cover
members meeting S. For a vertex x, let i_I(x) be the number of cover
members containing x. The new checked results include:

1. |S| <= t+r.
2. |S| <= t+c_I(S)+1.
3. deg_G(x)+i_I(x) <= t+r for each x.
4. |I_j|+1 <= t+r for each member j.
5. sum_x deg_G(x)+sum_j |I_j| <= n(t+r).

The first five statements assume the actual family and its full coloring
requirements. They do not silently infer a family from an unattained
infimum, and they do not need an exact chromatic-number premise on G
beyond the explicitly stated hypotheses.

For a supplied attained minimum cover, every member has a private
requirement: there is a proper coloring and apex color for which that
member is uniquely capable of providing all other colors. Otherwise
deleting the member would contradict minimality. Consequently each
minimum-cover member contains at least q-1 vertices.

When G additionally has chromatic number exactly q, the earlier
attainment theorem supplies such a minimum cover. The checked edge
inequality is therefore

    2|E(G)| + tau(G,q)(q-1) <= n(t+tau(G,q)).

The proof counts original-clone incidences in both directions, uses the
private-requirement size bound, and applies the pinned Mathlib
degree-sum identity. All quantities are finite cardinalities. The
additive form avoids truncated subtraction and allows t=0.

The packet also proves invariance of tau under adjoining arbitrary
isolated vertices, and the finite independent-set deletion/coloring
bounds used by these inequalities. The previous checked packet proves
surjective independent blow-up invariance.

## Correctly retained failed attempt

Run 46380330428 rejected the earlier 14-pair quantitative candidate.
It had three cardinality presentation mismatches between CloneAt and
neighborSet. The actual compiler returned 1 and inserted sorryAx into
five dependent theorem/guard pairs. Zero pairs were accepted from that
run.

The repair introduces three explicit identity-on-values equivalences and
uses Fintype.card_congr followed by Nat.card_eq_fintype_card. No theorem
statement or old guard changed. The successful run checks all 14 repaired
pairs together with the seven private-requirement and summed-incidence
additions. Original rejected evidence is preserved alongside the success.

## Completed ordinary construction results

These results have complete ordinary proofs and independent exact finite
checks, with their own scope explicitly distinguished from Lean checks.

- The specified partial-clone transformation fails on C9 with S={0,3}:
  its 18-vertex, 35-edge output remains exactly 3-chromatic. The explicit
  coloring and every edge are certified.
- Adding a new common neighbor of S propagates such a failed instance.
  The strengthened example has 20 vertices and 40 edges. Thus requiring
  S to have a common neighbor alone does not repair the rule.
- For every odd cycle C_n, n>=5, and independent pair S, let p and q be
  the two arc lengths. The output is 3-chromatic exactly when the odd
  arc has length 3; otherwise it is 4-chromatic. The proof covers every
  n and every labeling. Two separate exact implementations agree on
  all 516 independent pairs on C5,C7,...,C19.
- In that cycle family the proposed non-extension premise has no
  nonvacuous instances: when its domain T is one-colorable, that coloring
  extends. The failures satisfying the original premise have odd arc 3
  and even arc at least 6.

See gadgets/ODD_CYCLE_PARTIAL_CLONE_CLASSIFICATION.md,
gadgets/COMMON_NEIGHBOR_OBSTRUCTION.md, and their certificate files.
None refutes a bare existential graph-order assertion or R2.H2.

## Current frontier

The original asymptotic obligation remains:

    for every m>=1, eventually
    m*h(q+1) <= (m+1)*h(q).

Through the already checked finite recurrence, a sufficient and
pointwise equivalent budget requires a single actual base of order
h(q)+t and an actual cover of size r with

    m*(t+r+1) <= h(q).

The present inequalities constrain possible bases and covers; they do
not construct uniformly small ones. The next work applies them to the
unpruned partial-clone construction, proves its roughly 3/2 order
barrier, completes the corrected palette-three criterion, and tests
constructions that can evade that barrier.
