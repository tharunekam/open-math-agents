# Independent handoff: the bounded-orbit counting transfer for Erdős 1162

## Status and exact scope

This is an ordinary mathematical proof and implementation review, not a Lean proof, a target claim, or a novelty claim. It was prepared independently of worker ownership. It identifies a concrete counting bridge for the sibling obligation

`Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R2.H2.R1.H1.R1.H2`.

The exact ID is assigned to worker w05 by the fleet's deterministic shard rule, according to the coordinating agent. The author subagent took no worker or target lease. The coordinating agent subsequently reported holding a w09 independent-review lease, generation 2, with no exact-target lease; that review does not change w05's target ownership. The adjacent structural-generation H1 is occupied by an existing contribution according to the controller's run history; this handoff does not reconstruct it. Absence of an H2 proof at the pinned main snapshot is not evidence that the target is currently unclaimed elsewhere.

The useful result is a complete elementary proof of the kernel-plus-lifts counting bridge, together with a conditional proof of H2 that avoids formalizing Goursat normalizer quotients and the asymptotic number of integer partitions. Two substantial external group-theoretic inputs remain explicit.

Repository references below are pinned snapshot evidence. This review makes no canonical proof submission, establishes no new catalogue closure, and asserts no new Lean-checked theorem.

## 1. Pinned repository evidence

Only `tharunekam/open-math-agents` was inspected as a GitHub repository.

The main snapshot is `528f38f78a24a16b211dc1bb4b27fe3e1b376221`.

| Repository path | Git blob | Relevance |
| --- | --- | --- |
| `reductions/Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.lean` | `accd50002e9db5066459b172031d6fbca6006fbc` | Splits the asymptotic into an elementary lower bound and the upper bound. |
| `reductions/Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R2.lean` | `c7e7589559b7a2a3e081ba9a94e615d554aeb606` | Splits the upper bound into nilpotent counting and a transfer to all subgroups; contains `logb_two_le_four_sqrt`. |
| `reductions/Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R2.H2.R1.lean` | `e1832bdf143eef180e4c87920bb7cb456c476f42` | Separates the soluble stage from generation by a soluble subgroup and one element. |
| `reductions/Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R2.H2.R1.H1.R1.lean` | `6794c43a04cce6cfdead924756ed42efa19fc949` | Defines the exact H2 below. Its H1 is the separate structural result. |
| `proofs/Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R2.H2.R1.H1.R1.H3.lean` | `e37b5d863aa95c31b54984c8e6b60349c2e40626` | Existing proof text of the soluble permutation-group order bound `|D| <= 4^n`. It was read, not compiled in this session. |

The exact H2 proof path returned HTTP 404 at this main snapshot. The complete reductions directory tree, Git tree `19b8f7e97ff198a9a3fb3da57e0e41aa74047885`, had 12,659 entries and no deeper reduction under this H2. These facts describe this repository snapshot only.

The H2 statement in blob `6794c43...` is:

```lean
def H2 : Prop :=
  ∃ (C : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ g : ℕ → ℝ, Monotone g →
    (∀ (n : ℕ) (D : Subgroup (Equiv.Perm (Fin n))), Group.IsSolvable D →
      (∀ i : Fin n, Nat.card (MulAction.orbit D i) < C) →
      (Nat.card (Subgroup D) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + g n)) →
    ∀ n : ℕ, (Nat.card {A : Subgroup (Equiv.Perm (Fin n)) // Group.IsSolvable A} : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + g n + K * n * Real.sqrt n)
```

Historical context, not fresh acceptance evidence: `research/hourly-lean/STATE.json` at `bf238e0d61788efe93a70c0d25fb124d569f1b10` records the old contribution #85229 on a different nilpotent-counting branch. The w03 seed state at `b70eaf30a50b3a90e083ca194330d582a619922e`, blob `31761a3359ddf88f2a3091ade7131358d5af5abd`, is older than subsequent controller runs and must not be used to infer current availability.

## 2. Primary source and the genuinely separate input

Primary paper: Colva M. Roney-Dougal and Gareth Tracey, *Subgroups of symmetric groups: enumeration and asymptotic properties*, arXiv:2503.05416, https://arxiv.org/html/2503.05416v1 .

Source map, paraphrased:

- Theorem 1 gives the leading exponent `n^2/16` for the subgroup count.
- Proposition 6.2 supplies an absolute constant zeta such that soluble permutation groups with nontrivial orbits of length at least m have generator number at most `zeta*n/sqrt(log_2 m)`.
- Theorem 6.4 transfers a bounded-orbit subgroup estimate to an unrestricted one.
- Theorem 8.6(i) bounds conjugacy classes of maximal transitive soluble subgroups by `2^(13n)`; part (ii) supplies an exponential order bound.
- Proposition 8.7 combines that transfer with the separate nilpotent-generation theorem.

The handoff below proves the finite counting mechanism and a simpler sufficient combinatorial transfer. It does not prove Proposition 6.2 or Theorem 8.6(i). The existing repository proof of H3 already supplies the weaker order estimate sufficient here.

## 3. Kernel-plus-lifts reconstruction

**Lemma 1 (general reconstruction).** Let pi: G -> B be a group homomorphism. Let K and L be subgroups of G, with L <= K and pi(L) = pi(K). Then

`K = (K intersection ker(pi)) join L`.

**Proof.** The right-hand side lies in K. For g in K, equality of the images supplies l in L with pi(l) = pi(g). Then g*l^(-1) lies in K and in ker(pi). The identity `g = (g*l^(-1))*l` puts g in the right-hand side. No finiteness, normal-complement theorem, or quotient classification is required.

**Corollary.** Suppose K <= A x B, and b_1,...,b_k generate the B-projection of K. Choose lifts x_i = (a_i,b_i) in K and put

`H_K = { a in A : (a,1) in K }`.

Then K is generated by `H_K x {1}` together with the x_i. Indeed, take L to be the subgroup generated by the lifts and apply Lemma 1 to the second projection. The image of L contains the chosen generating tuple and therefore equals the image of K.

This works with k = 0: the B-projection must then be trivial, and K = H_K x {1}. A tuple shorter than k is padded with identity elements and their identity lifts.

## 4. The finite counting bridge

**Lemma 2 (family bound).** Let A and B be finite groups, let F be any family of subgroups of A x B, and let H be any family of subgroups of A. Assume that every K in F has H_K in H and that its B-projection can be generated by at most k elements. Then

`|F| <= |H| * (|A|*|B|)^k`.

**Proof.** For each K in F choose exactly k projection generators and lifts, padding by identities. Encode K as `(H_K, (x_1,...,x_k))`. The preceding reconstruction recovers K from this code, so the encoding is injective into `H x (A x B)^k`. Count this finite product.

This is a bound on a family with a generator condition on **every actual B-projection**. It does not require all subgroups of B to satisfy the condition. No closure property of F is assumed.

**Lemma 3 (sharper fixed-projection fiber).** Fix T <= B and an ordered k-tuple generating T. For fixed H <= A, the number of K <= A x B with kernel H_K = H and B-projection T is at most `|A|^k`.

**Proof.** Fix the B-coordinate of each lift to the selected generator of T. Only the k A-coordinates remain to be chosen. Reconstruction again makes a choice of these coordinates injective as a code for K.

The exponent is sharp. For A = F_p^a and T = F_p^k with their additive groups, take H = 0. Every linear map T -> A gives a different graph subgroup with trivial A-kernel and surjective T-projection. There are exactly `p^(a*k) = |A|^k` such graphs.

Lemma 2 is usually easier to formalize than Lemma 3 because it does not require selecting a common generator tuple separately for every T. It costs exactly the combined exponent needed for H2.

## 5. A full conditional transfer with an explicit K

Assume the following two group-theoretic inputs and the existing order bound:

1. **Large-orbit generation.** There is an integer C >= 2 such that every soluble T <= S_m whose orbits all have size at least C can be generated by at most `m/32` elements. Include m = 0 by the trivial group convention. Proposition 6.2 gives such a C, for example the maximum of 2 and `ceil(2^((32*zeta)^2))`.
2. **Transitive containers.** For each positive m, a family R_m of transitive soluble subgroups of S_m represents at most `2^(gamma*m)` groups, and every transitive soluble subgroup is contained in a conjugate of a member of R_m. Here gamma >= 0. Theorem 8.6(i), by taking representatives of maximal transitive soluble groups, gives gamma = 13.
3. **Order.** Every soluble D <= S_n has `|D| <= 4^n`. The pinned repository already contains a proof of this statement.

Let g: N -> R be nondecreasing, and suppose the exact local hypothesis in H2 holds for this C. We prove the H2 conclusion with `K = 8 + gamma`, hence K = 21 when gamma = 13.

### 5.1 Fix the orbit partition and the containers

Fix a partition P of the labelled set [n] into nonempty blocks. On each block O of size m, choose a labelled conjugate L_O of one of the transitive soluble containers R_m. Consider only the subgroups K of the product D = product_O L_O whose projection on **each** block O is transitive. These are exactly the candidates with orbit partition P that are contained in these containers.

Let d1 be the total number of points in blocks of size less than C and d2 the total number in the remaining blocks, so n = d1 + d2. Write D = A x B for the corresponding small-block and large-block products. A is a soluble permutation group on d1 points with every orbit smaller than C, so

`|Sub(A)| <= 2^(d1^2/16 + g(d1))`.

For each candidate K, let T be its B-projection. T is soluble and is transitive on every designated large block. Therefore its orbits are precisely those blocks, all of size at least C. Input 1 applies to this **T**, giving at most d2/32 generators. Set `k = floor(d2/32)`; integer generator numbers and identity padding give a tuple of length k for each T.

Apply Lemma 2 with all A-kernels allowed, and use `|D| <= 4^n`:

```
|candidates in D|
  <= |Sub(A)| * |D|^k
  <= 2^(d1^2/16 + g(d1) + 2*n*k)
  <= 2^((d1^2 + n*d2)/16 + g(d1))
   = 2^((n^2 - d1*d2)/16 + g(d1))
  <= 2^(n^2/16 + g(n)).
```

The spare term `d1*d2/16` is explicit. There is no missing mixed term. In particular, replacing the kernel-plus-lifts step by independent counts of small and large subgroups without an extension code would not justify this estimate.

### 5.2 Count labelled partitions without integer-partition asymptotics

For n >= 1, encode a set partition by the function sending each point to the least point in its block. The function determines its fibers and hence determines the partition. There are at most `n^n` such functions.

For one partition P, the number of labelled container choices is at most

`product_(O in P) (m_O! * 2^(gamma*m_O))
 = 2^(gamma*n) * product_(O in P) m_O!
 <= 2^(gamma*n) * n!`.

The factorial inequality follows either from the integral multinomial coefficient or from the injection of independent block permutations into permutations of the whole set. Counting all m! possible conjugating permutations only overcounts the actual conjugates, which is harmless.

Every soluble subgroup is covered by at least one choice: take its actual orbit partition, then a transitive soluble container for each orbit projection. Multiplying the three upper bounds, and using n! <= n^n, gives

`|Sub_sol(S_n)| <= 2^(n^2/16 + g(n) + 2*n*log_2(n) + gamma*n)`.

The existing lemma `logb_two_le_four_sqrt` gives `log_2(n) <= 4*sqrt(n)` for n >= 1. Also sqrt(n) >= 1, and gamma >= 0. Thus

`2*n*log_2(n) + gamma*n <= (8+gamma)*n*sqrt(n)`.

This proves the target conclusion for n >= 1. For n = 0, the unique permutation group and its subgroup lattice are trivial. The local H2 premise at n = 0 gives exactly `1 <= 2^(g(0))`, which proves the global conclusion. No additional assumption that g is nonnegative is needed.

**What this removes:** Goursat classification, normalizer quotients, homomorphism counting, a Hardy–Ramanujan estimate, and counting conjugacy classes of whole products. **What remains:** the two explicit deep inputs above, orbit restriction and relabelling, and the finite injections described here. This is a conditional proof of the exact H2, not a proof of those inputs.

## 6. Concrete counterexample to the hereditary-generator shortcut

The implication

`D is k-generated ==> every subgroup of D is k-generated`

is false, even for transitive soluble permutation groups. Consequently `|Sub(D)| <= |D|^k` cannot be deduced from a generator bound for D itself.

Construct P_0 = 1 on one point and recursively

`P_r = C_2^(2^(r-1)) semidirect P_(r-1)`,

where the top group permutes the `2^(r-1)` adjacent pairs and the base independently swaps the two points in each pair. Then P_r acts faithfully and transitively on n = 2^r points, is a 2-group, and has order `2^(n-1)`. These claims follow by induction: the base has order `2^(n/2)` and the top has order `2^(n/2-1)`.

P_r is generated by at most r elements. Lift r-1 generators of the top group and add one swap in the first pair. Conjugation by the transitive top group supplies the swap in every pair and hence the whole base.

The base E_r = C_2^(n/2) needs n/2 generators. When r >= 2, split it as F_2^(n/4) x F_2^(n/4). The graphs of all linear maps between the two factors give `2^(n^2/16)` distinct subgroups of P_r.

Take r = 8. Then n = 256, P_8 is eight-generated, and

`|Sub(P_8)| >= 2^4096 > 2^2040 = |P_8|^8`.

This example even matches the intended numerical bound `k = n/32 = 8` on the container itself. Its base E_8 has 128 generators and 2-point orbits. Thus the failed inference is the propagation of the bound to subgroups, not a failure to give the container enough generators.

For any fixed threshold C, choose r >= 8 with 2^r >= C. Then r <= 2^r/32, so P_r is a large-orbit container meeting that numerical generator bound. Its base still violates it. The transfer proof must keep transitivity of every actual projection on the fixed large blocks; this is exactly the predicate retained in Section 5.1.

`counterexample_certificate.py` constructs the recursive generator permutations, checks transitivity and the stated exact arithmetic, and verifies finite graph-subgroup examples. It labels the enormous group orders as values of the proved recurrence; it does not claim to enumerate P_8 or its subgroup lattice.

## 7. Theorem-to-Lean map for a future authorized implementation

1. **Reconstruction helper.** For a homomorphism `pi : G ->* B`, prove the subgroup identity under `L <= K` and `L.map pi = K.map pi`. An elementwise proof uses membership witnesses in `Subgroup.map`, then `g*l⁻¹`; it avoids quotient APIs.
2. **Lifted generating tuples.** Choose generators for `K.map pi` and lift them to K; the image of their generated subgroup equals `K.map pi`. Preserve the membership-in-K witnesses. Pad by 1 to the common `Fin k` length.
3. **Finite family encoding.** Use a subtype for the target family and a subtype for admissible kernels. Encode into their product with `Fin k -> A x B`. Injectivity follows from reconstruction. The repository already uses `Nat.card_le_card_of_injective`, `Nat.card_prod`, `Nat.card_fun`, and `Nat.card_fin`; these suffice for the final cardinal arithmetic.
4. **Orbit data.** Store the subgroup's actual partition and restrict its action to each block. Restriction to the union of large blocks must retain a proof that the image is transitive on every selected block. Merely declaring the product container transitive is insufficient.
5. **Partition code.** Code each orbit by its least element in `Fin n`. Equality of these functions recovers the orbit equivalence relation. Bound by `Nat.card (Fin n -> Fin n) = n^n`. This avoids numerical integer partitions.
6. **Labelled containers.** For each block, choose one representative and one permutation conjugating it. Overcount by m! choices of conjugator. The product of block permutation groups embeds in `Equiv.Perm (Fin n)`, giving the factorial-product bound.
7. **Exponent calculation.** Use `k <= d2/32`, `n=d1+d2`, and the identity `d1^2+n*d2=n^2-d1*d2`. Reuse the pinned logarithm-versus-square-root estimate and handle n=0 directly from the premise.

No uncompiled `.lean` proof file accompanies this handoff. Before implementation, the assigned worker must check current target occupancy and import availability, and distinguish a finite counting helper from completion of the two group-theoretic inputs. All Lean names above are either read from the pinned repository or descriptive type notation; no untested theorem-name claim is made for the new steps.

## 8. Source links

- Exact local target: https://github.com/tharunekam/open-math-agents/blob/528f38f78a24a16b211dc1bb4b27fe3e1b376221/reductions/Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R2.H2.R1.H1.R1.lean
- Existing order proof: https://github.com/tharunekam/open-math-agents/blob/528f38f78a24a16b211dc1bb4b27fe3e1b376221/proofs/Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R2.H2.R1.H1.R1.H3.lean
- Existing elementary logarithmic estimate: https://github.com/tharunekam/open-math-agents/blob/528f38f78a24a16b211dc1bb4b27fe3e1b376221/reductions/Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R2.lean
- Primary paper, Sections 6 and 8: https://arxiv.org/html/2503.05416v1

