# A086811: actual divisor partition and weight parity

This complementary module proves the finite-set and weight facts needed by
the existing parity-pairing helper. It is scoped to
**tharunekam/open-math-agents**, with public reads of the exact pinned Mathlib
dependency. It does not claim ownership of the A086811 target.

## Material result

For a positive natural number `M` and an odd prime `ell` with

```text
ell | M,    ell^2 does not divide M,
```

define

```text
rest = divisors d of M such that M/d is even;
reps = divisors d of M such that M/d is odd and ell does not divide d;
pair d = d*ell;
weight d = (M/d : Nat), cast to Int.
```

`divisor_pairing_data` establishes all six actual set/weight inputs used by
`OMA.Research.A086811.two_dvd_weighted_sum_of_pairing`:

| Existing helper input | Result proved by this module |
| --- | --- |
| `hcover` | `M.divisors = rest ∪ (reps ∪ reps.image pair)` |
| `hrest_disjoint` | The remainder is disjoint from both pair halves. |
| `hinj` | Multiplication by `ell` is injective on representatives, in fact on all natural numbers. |
| `hpair_disjoint` | No representative belongs to the image. |
| `heven` | Every remainder weight is divisible by two as an integer. |
| `hweights` | The two weights in every represented pair have even integer sum. |

These are conclusions, not hypotheses. The main theorem assumes only the
five displayed number-theoretic inputs: positivity, primality, oddness,
divisibility by `ell`, and exclusion of its square.

Two additional theorems connect directly to the earlier cyclotomic module:

- `four_dvd_of_dvd_of_odd_quotient`: if `4|M`, `d|M`, and `M/d` is odd, then
  `4|d`.
- `representative_cyclotomic_index`: if `4|M`, every constructed
  representative satisfies both `1<d` and `4|d`.

The source contains 19 theorems and three concrete definitions. Ten substantive
declarations have exact expected-type guards.

## Why the construction works

If a representative `d` omits `ell`, Euclid's lemma applied to
`M=d*(M/d)` forces `ell | M/d`. Thus `d*ell` divides `M`.
The exact quotient relation is

\[
\frac{M}{d}=\ell\frac{M}{d\ell}.
\]

The proof cancels the positive natural number `d` after reconstructing both
products as `M`. This is cancellation in the natural numbers, where it is
valid; it has no connection to cancellation in a truncated polynomial ring.

Because the left side is odd, the image weight `M/(d*ell)` is odd. Conversely,
an odd-weight divisor containing `ell` has the representative `d/ell`.
Exact division gives `(d/ell)*ell=d`; the square exclusion ensures that
`ell` no longer divides `d/ell`. Since `ell` is odd, its representative's
weight remains odd. This establishes coverage in both directions.

Representatives omit `ell`, whereas every image contains it, giving
disjointness of the two halves. Both halves have odd weights, so neither
meets the even-weight remainder. Finally,

\[
\frac{M}{d}+\frac{M}{d\ell}
=(\ell+1)\frac{M}{d\ell}
\]

is even. The source explicitly transfers the resulting natural divisibility
witness to the integer weights; it never replaces a natural quotient by an
integer quotient implicitly.

For the additional support input, an odd quotient is coprime to two and hence
to four. From `4|M=d*(M/d)`, coprime cancellation gives `4|d`. Divisors of a
positive `M` are positive, so these representatives are at least four.

## Source and verification status

**This is a candidate Lean module awaiting a real compiler check.** The
ordinary argument, pinned API usage, and guard signatures received an
independent review. No local Lean executable is available, and no compilation
or axiom-audit success is claimed here.

| Frozen input | SHA-256 |
| --- | --- |
| `DivisorPairing.lean` | `73033d7932b0e57a21f5c098668b5f42f412087b5a863428511b36f7883780a2` |
| `DivisorPairing.guard.lean` | `4adcf7d31e1d0531d7dd33b491cdce7685bcd547ef53dd059c501d617ae35b04` |
| `DivisorPairing.declarations.json` | `3dbaad8c907ce907f77837033e580ccdc5cd0a0ca6e0b0214f2a31e14e292e54` |

Each named guard repeats the complete expected theorem type and applies the
absolute source declaration. The guard file has no repeated import header.
The separate helper verifier should append it to the exact source, elaborate
with Lean `v4.33.1` and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`, and audit the selected declarations
and their guards. Static token checks are supplementary only.

`API_AUDIT.json` records the dependency blobs and distinguishes inspected
declarations from pinned usages of core arithmetic APIs. Key source files are
[`NumberTheory/Divisors.lean`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/Divisors.lean),
[`Algebra/Ring/Parity.lean`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Ring/Parity.lean),
[`Data/Nat/Prime/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Nat/Prime/Defs.lean),
[`Data/Nat/Prime/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Nat/Prime/Basic.lean),
and
[`Data/Nat/GCD/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Nat/GCD/Basic.lean).

## Independent mathematical review

The separately prompted reviewer checked the current source and all ten
guards. The review found no mathematical gap or concrete guard-order error.
Its supplementary inline arithmetic check reported 665 eligible `(M,ell)`
panels for `1<=M<=500`, 1,320 pair orbits, and 4,422 divisor memberships,
including the `4|M` support implication. These are finite checks, not Lean
verification or a proof of the universal theorem.

The reviewer also found useful omission counterexamples:

| Hypothesis removed | Counterexample to the proposed partition |
| --- | --- |
| `ell^2` does not divide `M` | `M=9, ell=3`: the divisor 9 is missed. |
| `ell` is odd | `M=2, ell=2`: the divisor 2 is missed. |
| `ell` is prime | `M=9, ell=9`: the image incorrectly contains 27. |
| `ell | M` | `M=1, ell=3`: the image incorrectly contains 3. |

The full review record is separate from any eventual compiler verdict.

## Integration and remaining scope

`INTEGRATION.md` spells out the direct application to the existing helper and
to the earlier coefficient bridge. The exact A086811 main proof still needs
to instantiate `M=n*primorial n`, construct the required Bertrand prime,
prove it occurs exactly once in `M`, exclude `q` from `M`, normalize the
rational sum, and handle index two separately. Nonnegativity is untouched.

The live w07 run remains the target owner. A stale worker checkpoint was read
only to inspect existing code; it was not treated as live lease authority.
The coordinator independently confirmed the current w07 lease.
This subtask edited only its new isolated directory, and did not alter the
first compiler batch, worker branches, target leases, or official checker.
