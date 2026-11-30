# A complete candidate for the degree-chain count

## Result and status

`FactorizationChainCount.lean` is a standalone candidate with the exact ordered-factorization bound needed by the coarse-container argument:

```lean
theorem card_factorization_chains_le (n : ℕ) :
    Nat.card {l : List ℕ // (∀ a ∈ l, 2 ≤ a) ∧ l.prod = n} ≤ 2 ^ n
```

It also proves the stronger underlying combinatorial bound

```lean
theorem card_bounded_positive_lists_le (n : ℕ) :
    Nat.card {l : List ℕ // (∀ a ∈ l, 0 < a) ∧ l.sum ≤ n} ≤ 2 ^ n
```

These are direct cardinalities of the stated list subtypes. The injection and the finiteness of those subtypes are proved in the file. No sorting theorem, composition-count formula, unproved injectivity hypothesis, or desired cardinal inequality is assumed.

The source is frozen at SHA-256 `a4277d148c8384f2e61b97e1c3dafc0ff329ca730666f3ecbe756e9322f5830f`. **It has not been compiled or kernel-checked in this session.** It contains complete proof bodies, but the elaboration points below still need the authorized runtime check.

The file imports only `Mathlib`, uses namespace `FactorizationChainCount`, and does not declare `OMA.solution` or any catalogue target. It is independent of the three prior frozen source files, which remain unchanged.

## The endpoint encoding

Define the finite endpoint set recursively by

```lean
def endpoints : List ℕ → Finset ℕ
  | [] => ∅
  | a :: l => insert a ((endpoints l).image (fun b => a + b))
```

For example, a list `[a,b,c]` gives the set `{a,a+b,a+b+c}`. The recursive definition avoids dependence on a partial-sum, list-sorting, or adjacent-difference library interface.

The source proves the membership characterization

`k ∈ endpoints (a :: l) ↔ k = a ∨ ∃ t ∈ endpoints l, a+t = k`.

Three immediate consequences are then proved:

- The head `a` is an endpoint.
- Every endpoint of `a :: l` is at least `a`.
- Every endpoint of a positive list is positive, and every endpoint of any natural-number list is at most its total sum.

The last upper bound is an induction on the list. A head endpoint is at most `a + l.sum`; a translated tail endpoint `a+t` is at most that quantity by the induction hypothesis `t ≤ l.sum`.

## Injectivity on positive lists

The central theorem is

```lean
theorem endpoints_injective_on_positive (l : List ℕ) :
    ∀ m : List ℕ, (∀ a ∈ l, 0 < a) → (∀ a ∈ m, 0 < a) →
      endpoints l = endpoints m → l = m
```

The proof inducts on `l` and distinguishes whether `m` is empty.

An empty and a nonempty list cannot have the same endpoint set: the head of the nonempty list belongs to its set, whereas the empty list has no endpoints.

For two nonempty lists `a :: l` and `b :: m`, equality of endpoint sets puts each head in the other list's endpoint set. The lower-bound property therefore gives `a ≤ b` and `b ≤ a`, hence `a = b`.

To cancel this common head, take an endpoint `k` of the first tail. Positivity gives `k > 0`. The translated value `a+k` is an endpoint of the full first list and therefore of the second. Its membership in the second endpoint set has two possibilities:

1. `a+k = a`, which contradicts `k > 0`.
2. `a+k = a+u` for an endpoint `u` of the second tail, which gives `u = k`.

Thus every first-tail endpoint is a second-tail endpoint. Reversing the argument gives equality of the two tail endpoint sets, and the induction hypothesis gives equality of the tails.

The positivity condition matters. Allowing zero entries would make `[1]` and `[1,0]` have the same endpoint set. The source retains the positive-entry hypotheses throughout the cancellation argument.

## Turn bounded endpoint sets into binary functions

For each `n`, define

```lean
def endpointCode (n : ℕ) (l : List ℕ) : Fin n → Fin 2 :=
  fun i => if i.1 + 1 ∈ endpoints l then 1 else 0
```

If `l` is positive and `l.sum ≤ n`, every endpoint `k` lies in the integer interval `1,...,n`. Its coordinate is the element of `Fin n` with value `k-1`. The source constructs this index from the proved inequalities and verifies that its value plus one is `k`.

Equality of two endpoint-code functions consequently implies equality of their endpoint sets. If `k` belonged to the first set but not the second, evaluation at coordinate `k-1` would give `(1 : Fin 2) = 0`. Applying `Fin.val` would give the impossible natural equality `1 = 0`.

Apply this argument in both directions and use the positive-list endpoint injectivity theorem. The result is a proved injection

`{l : List ℕ // positive l ∧ l.sum ≤ n} → (Fin n → Fin 2)`.

The source obtains the list subtype's `Finite` instance from this injection using `Finite.of_injective`. It then applies `Nat.card_le_card_of_injective`, `Nat.card_fun`, and `Nat.card_fin` to obtain the cardinal bound `2^n`. No powerset-cardinality theorem is required.

## From sum bounds to ordered factorizations

For natural numbers `a,b ≥ 2`, one has `a+b ≤ ab`. The source proves this through nonnegative offsets `a=u+2`, `b=v+2`, so the difference is the visibly nonnegative quantity `uv+u+v`.

For a list all of whose entries are at least two, induction gives

`l.sum ≤ l.prod`.

The empty list satisfies `0 ≤ 1`, a singleton has equality, and a list with a nonempty tail uses the tail's product bound and the two-factor inequality. These two arithmetic proofs follow the already written `CoarseContainerArithmetic.lean` candidate and are copied into this file with attribution to keep the new candidate independently compilable. The earlier file is not imported or modified.

An ordered-factorization list with all entries at least two and product `n` is therefore a positive list with sum at most `n`. The map to that positive-list subtype keeps the same underlying list and is explicitly proved injective. Its cardinality is bounded by the general positive-list theorem, proving the exact final result.

## Boundary cases and interpretation

- The empty list is included. Its endpoint set is empty, its sum is zero, and its product is one. It is the required empty degree chain for degree one.
- The positive-list theorem holds at `n = 0`. Its only possible underlying list is empty, and the binary function space on `Fin 0` has cardinality one. The proof handles this without a separate case split: no positive endpoint can satisfy the upper bound zero.
- The ordered-factorization theorem also holds at `n = 0`. No positivity assumption on `n` was added to the statement.
- Lists are ordered. Equality is recovered from the ordered sequence of endpoint differences; permutations of factors are not identified.
- The theorem counts lists with one or many factors uniformly. There is no separate factor for the length of the chain.

For the coarse-container application, a chain's affine-factor choices have at most `2^(64 * l.sum)` possibilities. The sum/product lemma makes this at most `2^(64n)`, and the new final theorem supplies the at-most-`2^n` factor for the chain itself. The remaining finite-family assembly and group-action construction are separate obligations; this file does not assert the whole container theorem.

## Source/API boundary and remaining checks

The cardinal APIs are the same ones already read in the exact target reduction (Git blob `6794c43a04cce6cfdead924756ed42efa19fc949`) and the H3 source (Git blob `e37b5d863aa95c31b54984c8e6b60349c2e40626`) in `tharunekam/open-math-agents`. The H3 source also supplies the `Finite.of_injective` pattern. Those source observations are not new compilation evidence.

This component used local artifacts and previous same-repository source only. No new external source, repository, runtime, or remote write was used.

The concentrated elaboration checks are:

1. The standard `Finset.mem_insert`, `Finset.mem_image`, and `Finset.ext` interfaces used to unpack and compare the recursively defined endpoint sets.
2. The intended explicit/implicit argument inference for endpoint lemmas, particularly where a membership implication is passed as a proof of an `Iff` direction.
3. Simplification of `endpointCode` at a local `Fin n` index with value `k-1`.
4. The natural-valued coercion `congrArg Fin.val` applied to `(1 : Fin 2) = 0`.
5. Finiteness and `Nat.card` inference for the two list subtypes after their injections are constructed.

Every mathematical step behind these checks is proved in the source. The checks should be resolved by compiling the frozen candidate in the existing authorized helper-verification environment, not by assuming kernel success or weakening the target.
