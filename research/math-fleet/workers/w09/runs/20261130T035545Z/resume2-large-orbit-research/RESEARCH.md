# Large-orbit ordinary generation: a concrete route and its remaining theorem

## Verdict

The exact mathematical input has a primary-source statement: Roney-Dougal--Tracey, Proposition 6.2. It is not present as a proved Lean input in the inspected same-repository context. A literal translation of normal generation into ordinary generation would be unsound. The route below keeps an explicit elementary-abelian normal series and its generating data, so the final conclusion concerns actual ordinary tuples.

The substantive remaining external theorem can be restricted to a single kind of statement: **a submodule of an induced prime-field representation, with soluble transitive coset action, has at most `a*s/sqrt(log_2(s))` module generators**. The necessary primary result is Tracey, Theorems 1.6 and 1.3; see PRIMARY_SOURCES.md for exact URLs. The rest of this note develops a concrete certificate, kernel filtration, induction, and constant calculation. This is ordinary mathematical development and a formalization plan, not a kernel-accepted proof or a closure claim.

An intentionally generous constant `256` suffices for the proposed certificate bound. Consequently, once the obligations below are formalized, one can choose the explicit natural threshold

`C = 2 ^ 67108864 = 2 ^ ((32 * 256)^2)`.

No expansion or computation of this enormous numeral is required. Its size has no effect on the target, which only needs one fixed existential threshold independent of `g`.

## 1. Exact repository obligation and what existing inputs do

The inspected reduction is `fleet-resume/target-reduction.lean`, SHA-256 `a1dd496150dc4c80083fef30c8eacaaf2383a80ffc4997f309982b26d237e6c5`, Git blob `6794c43a04cce6cfdead924756ed42efa19fc949`, at same-repository commit `528f38f78a24a16b211dc1bb4b27fe3e1b376221`.

Its H1 assumes **short** actual orbits and supplies a nilpotent seed plus a bounded extra tuple for every subgroup. It does not supply short ordinary tuples for groups with large orbits. Its H3 is an order bound, at most `4^n`; even combined with greedy order-doubling, that gives a bound proportional to `2n`, not `n/32`. Its H2 is the global counting transfer we are developing. The large-orbit theorem is an internal sufficient lemma for this transfer, not an existing hypothesis we may silently reuse.

The exact sufficient tuple interface is:

```lean
-- Desired proposition; not an asserted theorem.
exists C : Nat, 2 <= C /\
  forall (n : Nat) (D : Subgroup (Equiv.Perm (Fin n))),
    Group.IsSolvable D ->
    (forall i : Fin n, C <= Nat.card (MulAction.orbit D i)) ->
    exists k : Nat, 32 * k <= n /\
      exists x : Fin k -> D, Subgroup.closure (Set.range x) = top
```

The prose identifiers in this display are intentionally schematic. `Interfaces.lean`, if provided, records actual Lean notation separately. Natural arithmetic gives `k <= n / 32`, and existing identity padding produces a tuple of length exactly `n / 32`. Applying `Subgroup.map` along the subtype homomorphism converts the internal top-closure statement to ambient closure equal to `D`, if needed by the kernel-lifts interface.

At `n = 0`, the permutation group and every subgroup are trivial; the empty tuple works. For positive `n`, the hypothesis `C >= 2` excludes fixed points. Hence the stronger assumption on every actual orbit is compatible with the primary result's assumption on nontrivial orbits. No transitivity assumption is introduced into the final input.

## 2. Why an operator-generator shortcut fails

For `S3`, the conjugates of one transposition generate the whole group, while no singleton generates `S3` as an ordinary group. Thus normal-generator count one is not ordinary rank one. Taking `N = G = S3` shows that the formula

`ordinary_rank(G) <= ordinary_rank(G/N) + normal_generator_count_G(N)`

is false under that literal interpretation. This is an original finite counterexample, reproducible by `check_counterexample.py`.

At the other extreme, in the transitive action of `C2 wr Ct` of degree `2t`, the normal base `C2^t` needs `t` ordinary generators, but one base coordinate and all its conjugates generate it. Consequently, a sublinear estimate for every normal subgroup of a transitive group cannot mean its ordinary rank. Neither interpretation can be swapped in silently.

These observations do not contradict the large-orbit theorem itself. They specify exactly why the formal proof must keep additional information about how generators of successive factors are lifted.

## 3. Safe certificate: an abelian normal series with explicit layer generators

Fix a finite group `G` and a normal subgroup `N`. A certificate consists of a chain

`1 = N_0 <= N_1 <= ... <= N_l = N`

of subgroups normal in **G**, together with, for each `i`, a tuple `X_i` in `N_i` such that:

1. `N_i/N_(i-1)` is elementary abelian over some prime field `Fp_i`;
2. the images of the G-conjugates of `X_i` span that factor over `Fp_i`.

The cost is `sum_i length(X_i)`. Repeated terms and zero-length tuples are permitted. Because the field is the prime field, linear span of conjugates and additive subgroup generation by conjugates agree. No additional field-basis multiplier is omitted.

This certificate supports the following ordinary-generation statement:

> If `H <= G` and `HN = G`, then adjoining all the tuples `X_i` to `H` generates `G`. In particular, a certificate for `N = G` supplies an ordinary generating tuple of length at most its cost, by taking `H = 1`.

### One-layer proof

Suppose `L <= K` are normal in `G`, `K/L` is abelian, a tuple `X` in `K` generates `K/L` using G-conjugates, and `HK = G`. Put `J = <H,X,L>`.

For arbitrary `g in G`, write `g = h*k` with `h in H` and `k in K`. For `x in X`, abelianness modulo `L` gives

`k*x*k^(-1) = c*x` with `c = k*x*k^(-1)*x^(-1) in L`.

Both `c` and `x` lie in `J`; conjugation by `h in H <= J` preserves `J`. Thus every `g*x*g^(-1)` belongs to `J`. The generating hypothesis then gives `K <= J`, and `HK = G` gives `J = G`.

Apply this step down the chain, from `N_l` to `N_0`. At each stage the already enlarged subgroup supplements the current normal term; no assertion that a normal closure by itself ordinarily generates the whole group is used.

The separate source candidate exposes the concrete product decomposition `g = h*k`, commutator membership, and closure hypothesis. Later wrappers derive these from normality, `H join K = top`, and the module-spanning statement. This keeps the generic proof small and its assumptions reviewable.

### Kernel/image concatenation

For a surjective homomorphism `pi : G -> T`, let `K = ker pi`. Given a G-normal certificate for `N intersect K` and a T-normal certificate for `pi(N)`, pull back the latter terms through `pi` and intersect with `N`. The resulting upper chain starts at `N intersect K` and ends at `N`. Each upper factor is equivariantly isomorphic to the corresponding image factor; therefore its tuple length is unchanged. Concatenating the two chains adds their costs.

This is an explicit series construction. It does not assume that an unspecified relative-generator number has a convenient extension inequality.

## 4. The restricted induced-module obligation

The required deep statement is the following, with all quantities ordinary finite-dimensional ones:

- `G` is finite;
- `H <= G` has index `s >= 2`;
- the image of `G` acting on its `H`-cosets is soluble;
- `p` is prime and `U` is an `Fp[H]`-module of finite dimension `a`;
- `W = Ind_H^G U`, and `M <= W` is a G-invariant linear subspace.

Then there is a tuple of `k` vectors of `M` whose G-translates span `M` over `Fp`, with

`k <= a*s/sqrt(log_2(s))`.

This is a weaker consequence of the cited induced-module and product-chain estimates, so no sharp constants, prime-counting theorem, insoluble classification, or small-degree database is required. It remains a theorem to formalize, not an allowed axiom or a premise to hide in the final target proof.

A concrete formalization can use `Representation.ind` or a finite monomial-coordinate model. In the latter, use the `s` cosets as coordinates, each carrying a copy of `U`, with the actual block-stabilizer cocycle giving the linear action. The module generator bound must cover **arbitrary invariant subspaces** of this induced module. A dimension bound on the whole induced representation only gives `a*s`, which loses the crucial square-root saving.

The mathematical work within this remaining theorem separates into: an ordered transversal for a soluble transitive coset action; a leading-coordinate reduction for module generators; a product-of-finite-chains antichain bound; and a central-binomial estimate. Current official documentation supplies representations, induction/coinduction, and Boolean Sperner, but the bounded API search did not locate this full quantitative theorem or the required general product-chain result.

## 5. Concrete kernel filtration in a minimal block decomposition

Take a soluble transitive group of degree `n = r*s`, with `r,s >= 2`, and the actual minimal-block coordinates already developed in this workspace. Let `R` be the primitive bottom image, `T` the transitive top image, `K` the kernel of the top projection, and `N` any normal subgroup of `G`.

Choose an R-normal elementary-abelian series `1 = R_0 <= ... <= R_e = R`, and write `a_i` for the prime-field dimension of `R_i/R_(i-1)`. In the full wreath base, put `B_i = R_i^s`. Since each `R_i` is normal in `R`, `B_i` is normal in the wreath group. The subgroups

`N_i = N intersect B_i`

therefore give a G-normal series from `1` to `N intersect K`.

The natural map of `N_i` to `B_i/B_(i-1)` has kernel `N_(i-1)`. Its quotient image is a G-invariant subspace. The ambient quotient is a product of `s` copies of `R_i/R_(i-1)` with the actual permutation of blocks and stabilizer action; it is the induced representation from the stabilizer of one block. This is the exact place where the induced-module estimate applies. Intersecting an arbitrary normal `N` causes no surjectivity assumption on individual coordinates: the estimate explicitly allows arbitrary invariant submodules.

Consequently this kernel certificate has cost at most

`(sum_i a_i) * s / sqrt(log_2(s))`.

For the image `pi(N)`, use induction on the smaller degree `s`. Pull back its certificate and concatenate as in Section 3. This establishes the full normal-subgroup certificate statement by strong induction, once the explicit estimates below are supplied.

## 6. Replace sharper primitive theorems by an existing coarse order bound

Let the primitive bottom degree be `r >= 2`. Its existing affine description supplies a faithful parameter map into `V x GL(V)`, with `|V| = p^d = r` and `p >= 2`. The already reviewed matrix-counting argument gives

`|R| <= r * p^(d*d) = r^(d+1)`.

Choose `m >= 1` with `2^(m-1) <= r <= 2^m`. Since `2^d <= p^d = r`, one has `d <= m`. Thus

`|R| <= 2^(m*(m+1))`.

Write `a(r) = m*(m+1)`. An elementary-abelian R-normal series exists by choosing minimal normal subgroups in successive finite soluble quotients. If its factor dimensions are `a_i`, the product formula for group orders gives

`2^(sum_i a_i) <= product_i p_i^(a_i) = |R| <= 2^a(r)`.

Hence `sum_i a_i <= a(r)`. The same construction for a normal `N <= R`, using R-normal terms, has total dimension at most `a(r)`. A vector-space basis of every factor provides a certificate of at most that cost.

This avoids needing a sharp primitive ordinary-generator estimate or a linear-in-logarithm composition-length theorem. Only the actual affine representation, elementary finite normal-series existence, finite-vector-space cardinalities, and the order product formula are used here. Their assembly into the claimed certificate still requires Lean development.

## 7. Complete original recurrence and an explicit constant

All logarithms in this section have base two. Put `x = log_2(r) >= 1` and `y = log_2(s) >= 1`. Define `a = m*(m+1)` as above.

First,

`a * sqrt(1+x) <= (m+1)^3 <= 64 * 2^(m-1) <= 64*r`.  (A)

The cubic estimate uses two finite bases (`m=1,2`). For `m>=3`, write `m=t+3`; then

`m^4 - (m+1)^3 = t^4 + 11*t^3 + 42*t^2 + 60*t + 17 >= 0`.

Combine this with the already independently reviewed inequality `m^4 <= 64*2^(m-1)`. For the first inequality in (A), use `x<=m`, `sqrt(m+1)<=m+1`, and `m<=m+1`.

Second, the natural inequality `r <= 2^(r-1)` implies `x <= r-1`. Therefore

`sqrt(1+x) <= sqrt(r) <= 3*r/4`,  (B)

where the last inequality follows by squaring, since `r>=2` implies `16<=9*r`.

Set `A=256`. Using (A), (B), and `y>=1`,

`(a+A)*sqrt((x+y)/y)`
` <= (a+A)*sqrt(1+x)`
` <= 64*r + (3*A/4)*r`
` = A*r`.

Multiplying by `s/sqrt(x+y)` gives the exact recurrence estimate

`(a(r)+256)*s/sqrt(log_2(s)) <= 256*r*s/sqrt(log_2(r*s))`.

The primitive starting case also follows from (A):

`a(r)*sqrt(log_2(r)) <= 64*r <= 256*r`.

It follows inductively that every normal subgroup `N` of a soluble transitive degree-`n` group has a certificate of cost at most

`256*n/sqrt(log_2(n))` for `n>=2`.

This is a bound on explicit abelian-series generating cost, not on the ordinary rank of every normal subgroup. The latter statement is false.

## 8. The intransitive case, with the kernel action retained

For a group `G` on several actual orbits, split off one orbit of size `r` and let `G1` and `G2` be its induced image and the complementary induced image. The combined map to `G1 x G2` is injective. The kernel of the projection to `G2` identifies with a normal subgroup `N1` of the transitive group `G1`.

Conjugation on that kernel factors through `G1`: an element acting trivially on the first orbit commutes with a kernel element supported only there. Thus a `G1`-normal certificate for `N1` transports to a G-normal certificate for the kernel. A certificate for `G2` pulls back; concatenating yields a certificate for `G`.

Repeat over the actual orbits. If their sizes are `r_i >= C >= 2`, then the cost is at most

`sum_i 256*r_i/sqrt(log_2(r_i))`
` <= 256*(sum_i r_i)/sqrt(log_2(C))`
` = 256*n/sqrt(log_2(C))`.

This argument explicitly controls orbit-projection kernels. Merely listing generating tuples for the transitive projection images would not establish the needed generation of their subdirect product.

For `C=2^67108864`, its logarithm is `(32*256)^2`, so the last bound is exactly `n/32`. The certificate-to-tuple argument produces an integer tuple length `k` satisfying `32*k<=n`. Empty supports and trivial kernels use empty certificates. This supplies precisely the internal H2 generation input, conditional on the enumerated Lean obligations.

## 9. Recommended implementation order and honest stopping point

1. Implement and kernel-check the small one-layer augmentation lemma with concrete product and commutator hypotheses.
2. Define finite normal-series certificates using explicit conjugate closures; prove descending augmentation, concatenation, and equivariant transport. These are useful independently of any quantitative representation theorem.
3. Build elementary-abelian normal series and prove their dimension budget from group order. Avoid relying on unverified group-specific `CompositionSeries` instances.
4. Formalize the actual kernel filtration in the already constructed wreath coordinates and identify its layers with induced-module subspaces.
5. Develop the restricted induced-module generator theorem. This is the major mathematical-library obligation; current induction/Sperner APIs alone do not close it.
6. Formalize the displayed elementary recurrence with constant 256, then perform the transitive normal-subgroup and actual-orbit inductions.
7. Convert to a `Fin k` tuple, pad to `n/32`, and connect to the reviewed kernel-lifts counting helper.

The finite-series and induced-module work has not been completed here. No existing theorem has been renamed to conceal this gap, and no unproved statement is introduced as an axiom or target solution. The small source candidate is separately marked uncompiled and requires independent review. All current verification-request packets remain unchanged.
