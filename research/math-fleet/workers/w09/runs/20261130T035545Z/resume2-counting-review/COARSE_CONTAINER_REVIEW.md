# Independent challenge review: coarse soluble transitive containers

## Verdict

**The proposed exponential container construction is valid as ordinary mathematics, with the qualifications made explicit below.** No counterexample or missing per-block type factor was found. The proposed bound `2^(129n)` and corresponding conditional transfer constant `K = 137` follow. The same elementary argument actually gives **`2^(65n)` containers and `K = 73`**, using the independently checked estimate `(log_2 q)^4 ≤ 64q`.

This review concerns an ordinary mathematical argument. It does not assert Lean elaboration, kernel verification, a completed H2 proof, canonical submission, or novelty. Only the current local work and ordinary reasoning were used; no external repository or webpage was read for this challenge.

## 1. Precise statement that survives the challenge

For each integer `n ≥ 1`, there is a finite family `F_n` of actual subgroups of `Sym(n)` such that:

1. Every member of `F_n` is soluble and transitive.
2. For every soluble transitive `G ≤ Sym(n)`, some `W ∈ F_n` and some `σ ∈ Sym(n)` satisfy `σ G σ⁻¹ ≤ W`.
3. `|F_n| ≤ 2^(65n)`.

This is a family of containers with coverage up to conjugacy. It is not a bound of `2^(65n)` on all labelled transitive soluble subgroups.

For a prime power `q = p^d ≥ 2`, fix one vector-space model `V_q = F_p^d` and one identification with a q-point set. Use as possible affine factors the groups `V_q ⋊ H`, where H ranges over the **soluble** subgroups of `GL(d,p)`. Allowing reducible H is harmless: translations already make each factor transitive. This avoids a separate irreducibility characterization in the family definition.

The cardinality estimate may count all subgroups of `GL(d,p)` as an upper bound. The actual container family must retain the solubility restriction. Including every linear subgroup as an actual factor would generally produce insoluble containers and would invalidate the desired statement.

## 2. Why one primitive action per wreath level suffices

Let G be a soluble transitive permutation group of degree n > 1. Choose a G-block Δ of minimum cardinality among blocks having more than one point; the entire domain is permitted.

The induced action `P = G_Δ^Δ` is transitive. Indeed, for x,y in Δ, transitivity of G gives g with gx = y, and the intersecting blocks gΔ and Δ must then coincide, so g belongs to the setwise stabilizer.

P is primitive. If E is a P-block within Δ, then it is also a G-block:

- An element of G not stabilizing Δ takes Δ, and hence E, to a disjoint block.
- An element stabilizing Δ respects the block property of E for P.

A proper nonsingleton E would contradict minimality of Δ. Thus P is primitive and soluble. Its degree q is at least two.

Let I be the set of translates of Δ, and let Q be the action induced by G on I. Q is soluble and transitive of degree `m = n/q < n`. Choose, for each block B, a transporter `t_B ∈ G` carrying Δ to B.

Under the identification of the original domain with `Δ × I`, g acts by

`(x,B) ↦ (a(g,B)x, gB)`, where `a(g,B) = t_(gB)⁻¹ g t_B ∈ G_Δ`.

Its induced local permutation lies in the **same group P for every B**. The relation

`a(gh,B) = a(g,hB) a(h,B)`

gives the wreath-product composition rule. Because the original permutation action is faithful, this realizes G as a subgroup of the imprimitive wreath product `P wr Q`.

This explicitly resolves the possible multiple-types objection. Different blocks do not require independently chosen primitive isomorphism types: transitivity and the transporters identify their stabilizer actions with one reference action. The ambient full base group `P^I` permits independent local elements; it does not require different factor groups.

Recursing on Q, using the same construction, gives a **right-associated** iterated imprimitive wreath product of primitive soluble factors. The factors have degrees `q_1,...,q_r ≥ 2` with product n. Choosing this association avoids needing an independent associativity theorem for arbitrary iterated wreath expressions.

At each step, the full wreath product is soluble: its base is a finite direct product of soluble groups and its quotient is soluble. It is transitive because its bottom group is transitive inside each block and its top group is transitive on the blocks. These properties continue through the iteration.

## 3. The primitive soluble affine description

The needed structural fact has an elementary ordinary proof.

Let P be a faithful primitive soluble permutation group of degree q > 1. Choose a minimal nontrivial normal subgroup N of P. Since N is soluble, its derived subgroup is proper; since that derived subgroup is characteristic in N and hence normal in P, minimality makes it trivial. Thus N is abelian.

Choose a prime p dividing `|N|`. The p-torsion subgroup is nontrivial, characteristic in N, and hence normal in P. Minimality makes it all of N. Consequently N is elementary abelian: `N ≅ F_p^d` for some d ≥ 1.

The N-orbits form a P-invariant block system. Primitivity and faithful action imply that N is transitive. An abelian transitive permutation group is regular: an element fixing one point fixes every point by commuting with a transitive set of translations, so faithfulness makes it the identity. Hence q = `|N| = p^d`.

After choosing a base point, P splits as `N ⋊ P_α`. Its point stabilizer acts faithfully on N by conjugation: an element centralizing N and fixing α fixes every point. This embeds the stabilizer into `Aut(N) = GL(d,p)`. The point stabilizer is soluble because it is a subgroup of P.

Identifying N with the fixed vector-space model conjugates P to an affine group `V_q ⋊ H` of the kind included above. No classification or enumeration of maximal transitive soluble groups is used. No irreducibility theorem for H is required for this containing family.

A formal implementation still needs the finite-group and permutation-action lemmas in this proof: existence and structure of a minimal normal subgroup, normal-orbit blocks, regularity, the point-stabilizer split, and the vector-space/linear-group identification.

## 4. Subgroup counting and the numerical constant

### A genuinely uniform generator bound

For any finite group L of order M ≥ 1, every subgroup H can be generated by at most `floor(log_2 M)` elements.

Build a generating tuple by repeatedly adjoining an element outside the generated subgroup until it equals H. Each proper enlargement multiplies the subgroup order by an integer index of at least two. A tuple of length j therefore gives `2^j ≤ |H| ≤ M`. Padding by identities gives a common length.

Each subgroup is determined by a chosen generating tuple, so

`|Sub(L)| ≤ M^floor(log_2 M) ≤ 2^((log_2 M)^2)`.

The case M = 1 gives one subgroup and one empty tuple. This argument proves a bound for **every actual subgroup** from its order growth; it does not assume that a generator bound for L itself is hereditary.

For `L = GL(d,p)` and `q = p^d`, let `t = log_2 q`. Since `p ≥ 2`, we have `d ≤ t`, and

`|GL(d,p)| ≤ p^(d^2)`,

`log_2 |GL(d,p)| ≤ d^2 log_2 p = d t ≤ t^2`.

Therefore the number of affine factor choices is at most

`|Sub(GL(d,p))| ≤ 2^(t^4)`.

Restricting to soluble H can only decrease the count.

### Exact elementary estimate: `t^4 ≤ 64q`

For q ≥ 2, set `k = floor(log_2 q) ≥ 1`. Then `t < k+1` and `2^k ≤ q`. It suffices to show

`(k+1)^4 ≤ 64 · 2^k`.

The five base cases k = 1,...,5 have ratios

| k | `(k+1)^4 / 2^k` |
| --- | --- |
| 1 | 8 |
| 2 | 81/4 |
| 3 | 32 |
| 4 | 625/16 |
| 5 | 81/2 |

All are less than 64. For k ≥ 5,

`((k+2)/(k+1))^4 ≤ (7/6)^4 < 2`,

where the last comparison is the integer inequality `2401 < 2592`. This proves the induction step. Thus `t^4 ≤ 64q`, and the proposed weaker coefficient 128 is also valid.

Each prime-power degree q consequently has at most `2^(64q)` possible affine factors in the construction.

## 5. Factorization chains, labels, and degree one

For a nonempty degree chain with factors at least two,

`q_1 + ... + q_r ≤ q_1 ... q_r = n`.

For two factors this is `a+b ≤ ab`, equivalent to `(a-1)(b-1) ≥ 1`. Induction proves the general case.

The number of ordered prime-power chains with product n is at most `2^n`. An explicit injection sends the chain to the set of its cumulative sums:

`{q_1, q_1+q_2, ..., q_1+...+q_r} ⊆ {1,...,n}`.

Sorting the set and taking differences recovers the chain. This accounts for the order of the factors and for varying chain lengths.

For a fixed chain, the number of factor choices is at most

`product_i 2^(64 q_i) = 2^(64 sum_i q_i) ≤ 2^(64n)`.

Multiplying by the number of chains gives `2^(65n)`. Duplicate wreath products only reduce the size of the resulting set of containers.

### Why no additional labelling factor enters this bound

Fix one model for each vector space and one bijection from the product model associated with each degree chain to the n-point set. These are fixed choices in the family definition.

The block transporters, affine basis choices, and relabelling of the quotient block set enter the conjugating bijection for a particular G. They do not create additional family members. Recursively conjugating Q into a chosen upper-level container and using the same affine relabelling within every bottom block embeds the whole action into the corresponding fixed wreath container.

The later H2 argument must still account for labelled conjugates. The existing handoff does so by allowing up to `m!` conjugating permutations on a block of size m. This factor belongs in that later union bound; it is not part of the size of this covering family.

For n = 1, take `F_1 = {1}`, equivalently the empty factor chain and the trivial action on one point. It covers the unique transitive subgroup and has size one. The positive-degree theorem therefore includes the required orbit blocks of size one. The n = 0 case of the final transfer remains the separate trivial-degree argument from the local counting premise.

## 6. Consequence for the conditional H2 constant

The existing kernel-plus-lifts transfer uses the following ingredients:

- A large-orbit generator bound giving at most `d_2/32` generators for each actual large-block projection once a fixed orbit threshold is chosen.
- A soluble permutation-group order bound `|D| ≤ 4^n`.
- At most `2^(γm)` soluble transitive containers in each degree m, covering transitive soluble subgroups up to conjugacy.
- The elementary partition and relabelling counts already described in the handoff.

For n ≥ 1, the final overhead is

`2n log_2 n + γn ≤ (8+γ)n sqrt(n)`,

using `log_2 n ≤ 4 sqrt(n)`. Thus:

| Container estimate used | γ | Resulting conditional K |
| --- | ---: | ---: |
| Original proposed coarse estimate | 129 | 137 |
| Independently verified stronger estimate | 65 | 73 |

The larger constant remains valid if the author prefers to retain it. The stronger estimate needs no additional structural argument.

This removes the need for the separate quantitative theorem counting conjugacy classes of maximal transitive soluble groups. The large-orbit generator theorem remains an independent quantitative group-theoretic input. The soluble order bound is also still required; the prior handoff identifies an existing same-repository proof of it, but this review does not revalidate that proof's compilation.

## 7. Exact remaining dependencies and disposition

The ordinary argument supplies the container count without maximal-group classification. A Lean implementation still needs:

1. Finite permutation blocks, the primitive action of a minimal nonsingleton block stabilizer, and the transporter-based imprimitive wreath embedding.
2. The elementary-abelian regular normal subgroup and affine description of a primitive soluble group.
3. Solubility and transitivity of the chosen wreath containers, fixed finite-set relabellings, and coverage expressed as conjugate subgroup inclusion.
4. Uniform subgroup-generator counting by order growth, the linear-group cardinality estimate, and the elementary factor-chain and exponential inequalities.
5. For full H2: the large-orbit generator theorem, the existing soluble-order bound, actual-projection orbit preservation, action restriction/relabelling, and the previously reviewed finite counting bridge.

No mathematical repair to the proposal was required beyond making the family definition and conjugacy scope precise. In particular, **restrict the actual linear complements to soluble H**, **fix the right-associated action model**, **keep the labelled-conjugate factor in the later transfer count**, and **include the trivial degree-one container**.

The review result is ordinary mathematical validation of this construction and its constants. Formal acceptance remains outstanding.
