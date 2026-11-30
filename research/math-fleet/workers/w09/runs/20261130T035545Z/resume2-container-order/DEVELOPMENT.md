# Order bounds from the actual constructed containers

## Frozen sources and status

The package proves the order estimate needed by the support split from the actual affine, wreath, and labelled orbit containers. No separate Dixon theorem, soluble linear-group order estimate, or desired container-order inequality is assumed.

| Source | SHA-256 | Scope |
| --- | --- | --- |
| `AffineOrderArithmetic.lean` | `b24b96ed83a9bf709cd8c8930a3506093910401f2b3c61d1912a912a4b1e38b1` | 2,698 bytes; six arithmetic theorems |
| `ContainerOrder.inc` | `8f93696e317d898b3e548f9ddae90c0e7c867de71b9d316f13ffc6745340544f` | 12,309 bytes; 12 new public and two private theorems |
| `ContainerOrder.lean` | `4349807139c40fa744a7fa34eba4d6c1f7dab095a2827a531e3f6329d2c163ae` | 199,233-byte standalone bundle |

The arithmetic was drafted by root and revised with two proof-only robustness changes before freezing. The independent counting author reviewed all six final bodies without correction; its report is `resume2-container-order-arithmetic-review/REVIEW.json`, SHA `68615fe32fc1eca61118601b4d002c164ee0a9fb8f8cd84a9d3895218a7bee9a`. That review covers the arithmetic, not the new group-order composition. The latter is awaiting root's independent review.

No local Lean runtime was used. These are source candidates; there is no compiler result, kernel acceptance, or actual axiom report. No novelty or target acceptance is claimed.

## Final interface

The namespace `ContainerOrder` exposes:

```lean
theorem soluble_perm_order_nat (n : ℕ)
    (D : Subgroup (Equiv.Perm (Fin n))) [Group.IsSolvable D] :
    Nat.card D ≤ 4 ^ n

theorem soluble_perm_order_bound (n : ℕ)
    (D : Subgroup (Equiv.Perm (Fin n))) (hD : Group.IsSolvable D) :
    (Nat.card D : ℝ) ≤ (2 : ℝ) ^ (2 * (n : ℝ))
```

The real theorem has the exact input shape used by `SupportRelabelling.soluble_order_bound_of_fin`, `actual_support_product_order`, and `count_same_orbit_from_fin_hypotheses`. Thus the separate order input in that conditional reduction can now be supplied by this concrete source theorem, once checked in the pinned environment. The large-orbit generating-tuple theorem remains the unresolved quantitative input.

## Elementary affine arithmetic

For every natural `p ≥ 2` and every natural d, including zero, the arithmetic proves

\[
(p^d)^{d+1} \le 4^{p^d-1}.
\]

The proof uses `p ≤ 2^(p−1)`, the lower bound

\[
d(d+1)\le 2\sum_{j<d}p^j,
\]

and the exact geometric identity

\[
(p-1)\sum_{j<d}p^j+1=p^d.
\]

These imply `(p−1)d(d+1) ≤ 2(p^d−1)`, after which ordinary power monotonicity finishes the estimate. The subtraction terms are justified by explicit positivity. At d=0 both sides of the final estimate are one.

`ARITHMETIC_CHANGE.json` records the root draft hash `afeba0bb…`, final hash, and the two edits: replacing a nonlinear-automation step in the geometric identity with explicit algebra/rewrite steps, and deriving positivity from that identity rather than relying on an unconfirmed `Nat.one_le_pow` signature. No mathematical statement changed and no compiler diagnostic was observed.

## Actual affine subgroup order

The existing affine construction maps `linearPreimage H` onto `affineSubgroup H`. The preimage is a subgroup of the actual translation normalizer. The previously proved faithful parameter function sends a normalizer to its translation vector and its linear part. These concrete maps prove

\[
|\operatorname{affineSubgroup}(H)|\le |V|\,|\operatorname{GL}(V)|.
\]

The bound does not require H to be soluble. It counts all linear automorphisms. The existing linear-map cardinality estimate gives `|GL(V)| ≤ p^(d*d)`, where `d=Module.finrank (ZMod p) V`. The finite module cardinality identity gives `|V|=p^d`. Hence

\[
|\operatorname{affineSubgroup}(H)|
\le p^d p^{d^2}=(p^d)^{d+1}\le4^{|V|-1}.
\]

There is no need to prove that the formal finrank of the standard function space equals a separately stored presentation dimension. Its actual finite module cardinal and the arithmetic inequality suffice.

The canonical affine container is an actual homomorphic image of this affine group under its fixed labelling. The generic `card_map_le` uses the existing surjective map onto a subgroup image, so passing to the labelled container cannot increase its order. Its degree equality then gives `canonical_container_order n i ≤ 4^(n−1)`.

## Concrete wreath and iterated orders

For the defined concrete wreath action, the map

\[
(\beta\to P)\times Q\longrightarrow \operatorname{wreath}(P,Q)
\]

sends a local permutation tuple and top permutation to their actual action. The wreath membership definition supplies surjectivity, including either empty action-domain case. Therefore

\[
|\operatorname{wreath}(P,Q)|\le |P|^{|\beta|}|Q|.
\]

Induction on the actual degree chain proves

\[
|\operatorname{iterated}(l,c)|\le4^{\prod l-1}
\]

whenever every factor is at least two. The empty chain acts on `PUnit`; a concrete injection into `PUnit` proves its group has at most one element. For a nonempty chain with head q and tail degree s, the exponent is

\[
(q-1)s+(s-1)=qs-1.
\]

The source proves positivity of the tail product and handles the truncated natural subtractions explicitly. Conjugating by the one fixed chain label gives `transitive_container_order n i ≤ 4^(n−1)`.

## Full labelled orbit-container order and coverage

Each actual local fiber group is a conjugated transitive container, so its order is at most `4^(fiber_degree−1)`, and therefore at most `4^fiber_degree`. The existing `productOnto` maps the finite dependent product of these groups onto the actual product container. Its domain cardinality is the product of the local cardinalities.

A direct finite-product induction bounds that product by the exponential of the sum of the fiber degrees. The exact fiber-cardinality sum is n, giving

\[
|\operatorname{LabelledOrbitContainers.container}(n,i)|\le4^n.
\]

Finally, the already constructed covering family supplies a container containing every soluble `D ≤ Sym(Fin n)`. The subtype inclusion is injective, so D has no larger order. This proves the final natural estimate. The real estimate follows by the same natural-power/real-power conversion pattern already present in the sole repository's H3 source.

No global nonempty assumption is used. The degree-zero labelled family has its empty product container, whose order bound is one, and the coverage theorem already includes that case. The transitive degree-one case is handled by the empty chain.

## Exact dependencies, provenance, and checks

The standalone bundle consists of the exact frozen labelled-family source `7eacdf8cb79441ead7d62f02d950bd86ab5f39074ee97ed4bb045d0a45caaafd`, the frozen arithmetic body, and the new group-order extension. `INPUTS.json` records hashes, normalized body identities, and occurrence counts. Each dependency body appears once. Assembly retains one `import Mathlib`, two LF separators, and one final LF.

All project reads and writes were confined to the existing local work for `tharunekam/open-math-agents`. The mathematical and API inputs are the previously reviewed affine parameter injection, affine-image surjection, finite linear-map cardinality, concrete wreath action, finite product action, actual labelled container coverage, and same-repository H3 real-power conversion. No new repository or private data source was read. No external theorem is silently substituted for a requested proof.

`SOURCE_CHECK.json` records the exact hashes, theorem counts, unchanged adapter lexical policy, and source-byte-cap result. The assembled 199,233-byte source is below the 262,144-byte cap. Delimiter balance is a lexical check, not parsing. No helper request or workflow was modified by this package.

Independent review should focus on the nested affine/normalizer typeclasses, the finite module and linear-equivalence cardinal conversions, the orientation of the wreath surjection witness, the positive tail-degree subtraction identity, the finite dependent-product cardinality, and the final natural-to-real exponent conversion. Actual elaboration and kernel checking remain pending for all new proof bodies.
