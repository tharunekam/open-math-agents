# Primary sources and exact scope

The only project source read for this work is `tharunekam/open-math-agents`, already cached in this workspace. Public mathematical papers and official Mathlib API documentation were read under the coordinating agent's express research authorization. No other project repository, checkout, runtime, private data, or remote write was used.

## Mathematical sources

1. **Colva M. Roney-Dougal and Gareth Tracey, _Subgroups of symmetric groups: enumeration and asymptotic properties_, arXiv:2503.05416v1.**
   - HTML: https://arxiv.org/html/2503.05416v1#S6
   - PDF: https://arxiv.org/pdf/2503.05416v1
   - Proposition 6.2 supplies an absolute constant zeta with ordinary generator bound `d(G) <= zeta*n/sqrt(log_2(m))` for finite soluble permutation groups whose nontrivial orbits have size at least `m` (use `m >= 2`). Lemma 6.1 addresses operator generation of normal subgroups in transitive groups. Section 2.2's operator-generator convention and the ordinary-generator extension step require care: the literal normal-closure interpretation does not justify that step by itself. The PDF confirms the relevant notation; it is not merely an HTML rendering issue. This observation does not disprove Proposition 6.2. The independently developed certificate route in RESEARCH.md avoids that inference.
   - Retrieved references: `turn473524928view0`, `turn401771901view0`, `turn570247141view0`, `turn422525224view2`, `turn422525224view3`.
   - Version caution: the retrieved HTML and PDF show different internal date lines. Both identify the same arXiv v1. The relevant definitions and Section 6 statements were checked in both; this is not a claim that every byte of the two rendered formats is identical.

2. **Gareth M. Tracey, _Minimal generation of transitive permutation groups_, Journal of Algebra 509 (2018), 40-100; arXiv:1504.07506v3.**
   - HTML: https://arxiv.org/html/1504.07506v3
   - Abstract/version: https://arxiv.org/abs/1504.07506
   - Author manuscript hosted by the author's institution: https://pure-oai.bham.ac.uk/ws/files/147250737/transgens1.pdf
   - Theorem 1.6 bounds generators of a submodule of an induced representation. When the coset action is soluble and transitive, Theorem 1.3 gives the usable weaker bound `a*s/sqrt(log_2(s))`, for inducing dimension `a` and coset index `s >= 2`. These are module generators, not ordinary group generators. Lemma 5.8(i) identifies elementary-abelian layers in a wreath base with submodules of induced representations. Definition 4.10 confirms the operator-generator interpretation. A direct proof of the restricted kernel-layer construction is given independently in RESEARCH.md. The general insoluble cases, the sharp constant, number-theoretic estimates, and small-degree tables are unnecessary for our proposed route.
   - Retrieved references: `turn563975993view0`, `turn563975993view1`, `turn810242744view0`, `turn810242744view3`, `turn934131221view0`, `turn934131221view1`.

## Official Mathlib documentation inspected

These are current documentation observations, not checks against the pinned CI dependency or a running Lean compiler. Source links to other repositories were not followed.

| API area | Observed interface | URL |
| --- | --- | --- |
| Ordinary group generators | `Group.rank` and `Group.rank_spec`: a finite generating set of cardinality `Group.rank G`; `Group.rank_le_of_surjective` | https://leanprover-community.github.io/mathlib4_docs/Mathlib/GroupTheory/Rank.html |
| Explicit generator families | `Group.Generators` uses `Subgroup.closure (Set.range val) = top` | https://leanprover-community.github.io/mathlib4_docs/Mathlib/GroupTheory/Generators.html |
| Induction of representations | `Representation.IndV`, `Representation.ind`, and the induction/restriction adjunction | https://leanprover-community.github.io/mathlib4_docs/Mathlib/RepresentationTheory/Induced.html |
| Coinduction | Equivariant-function model `Representation.coindV` and `Representation.coind` | https://leanprover-community.github.io/mathlib4_docs/Mathlib/RepresentationTheory/Coinduced.html |
| Boolean antichains | `IsAntichain.sperner`, LYM inequalities for finite subsets | https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/SetFamily/LYM.html |
| Abstract finite series | `CompositionSeries` over a `JordanHolderLattice`; the viewed page still lists subgroup instances as a TODO | https://leanprover-community.github.io/mathlib4_docs/Mathlib/Order/JordanHolder.html |

The bounded search did not locate the required quantitative induced-submodule generator theorem, ordered coset transversal theorem, or product-of-chains width estimate as usable Mathlib declarations. This is a bounded search result, not an exhaustive proof of absence. The available induction and Sperner APIs do not themselves supply the missing estimates. In particular, Boolean Sperner does not automatically give the needed uniform bound for arbitrary products of chains.

No downloaded paper, complete dependency source, or external code was copied into the project artifacts. The report contains attributed mathematical statements, original derivations, and implementation obligations.
