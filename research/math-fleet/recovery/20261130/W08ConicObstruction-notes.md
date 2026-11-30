# W08: composing the nineteen-point algebraic obstruction

## Status and scope

The exact `W08ConicObstruction.lean` source is now kernel checked in the
three-module conic algebra profile. Run `46370507797`, job `141686665553`,
checked review commit `a1a94fb238894fbb76ead73fcea8703bec8f8f09` successfully.
The source SHA256 is
`8e924313308a15bd2a9f72cc5cb58dbdb4ca355b04c77a466fd5c435dd334ea5`.
Lean exited zero in 4.728 seconds, and all four expected reports used only
`propext`, `Classical.choice`, and `Quot.sound`. The fresh compiled output has
SHA256 `d2a8916e99ef1f393fd9d947d17ea505bd17fe08431e46819cc298bb1710f2ee`.
The exact source, compiled output, log, request binding, and report map were
independently read back from the digest-verified artifact. The complete profile
passed all 33 requested reports and its explicit empty geometry-stage gate.

The artifact ZIP SHA256 is
`bea335b4a056c4ce94b5eee9d0cb74d916642675857f2fc1fdd846a7fe6c64ec`.
The verified receipt and selected exact evidence are retained in
`hosted/evidence/46370507797/`. The earlier eleventh attempt blocked this
composition because its two imports failed; it never compiled this source.

This acceptance concerns the stated conditional helper. It changes no catalogue
target, worker state, or upstream repository, and it does not fill the separate
geometric hypotheses listed below.

The source imports only these local modules, both ultimately Mathlib-only:

| Import | Frozen source SHA256 | Required role |
| --- | --- | --- |
| `W08ConicRows` | `14988aad2d617bfa0508d8f295f55045f3335a6aa6e39dcb1a20cb58a523046a` | A nonzero quartic rules out eighteen equal rational rows. |
| `W08NineteenSaturation` | `e0b3e8087e055407016f855741ecdd375faf016aabcdf95587d29f52a9053faf` | Rainbow four-sets and no rainbow five-set force constant squared-color rows. |

Their mathematical provenance and original same-repository counting credits are
preserved in their respective notes. This composition adds elementary finite-set
transport and logical combination; it imports no geometric conjecture as a fact.

## Exact theorem

Let `X` be any nineteen-element finite subset of a type with decidable equality.
Let `c` color its triangles by real numbers. Assume:

1. Every four-element subset of `X` has four distinct triangle colors.
2. A function `f` is injective on `X` and takes nonzero real values there.
3. A real parameter `K` is nonzero.
4. For distinct `a,b,z` in `X`, the exact identity holds:

   `(c {a,b,z})^2 = ((f(a)f(b)+K)(f(a)f(z)+K)(f(b)f(z)+K)) /
   (4K f(a)f(b)f(z))`.

Then `X` has a five-element subset whose ten triangle colors are all distinct.
The source first proves that these hypotheses contradict the explicit universal
absence of such a five-set, then derives the positive existence statement.
Neither equal row sums nor a saturated color class is an input hypothesis.

The theorem permits an arbitrary carrier type. This avoids requiring a geometric
configuration to be recast as a set of real parameters before the theorem can be
used. The application may take `f(a)` to be the square of a normalized branch
parameter. That interpretation remains an obligation of the application.

## Proof and transport details

Choose any apex `a` in `X` and put `S = X.erase a`. Its cardinality is eighteen.
Nineteen-point saturation supplies a real constant `C` for the sum of squared
colors over each row `z` in `S.erase b`.

Set `U = S.image f`. Injectivity gives `U.card = 18`, and nonzero values give
the nonzero hypothesis at every element of `U`. For each `b` in `S`, the private
image lemma proves the literal equality

`(S.erase b).image f = (S.image f).erase (f b)`.

The forward direction uses injectivity to exclude `f(b)` from the erased image;
the reverse direction excludes `b` from a chosen preimage. The finite sum is then
transported by the injective-image sum theorem, not by assuming a bijection or
dropping duplicate parameters.

The exact squared-color identity turns the transported row into
`sum (v in U.erase u), RadiusSquare (f a) K u v = C` for every `u` in `U`.
`W08ConicRows.no_uniform_rows_eighteen` contradicts these eighteen uniform rows.
This uses its full rational formula, including the inverse-square term which
produces the nonzero quartic coefficient.

## Independent expanded guards

Both public conclusions have independent guards displaying the complete rational
expression in place of `RadiusSquare`. The guards retain all cardinality,
injectivity, nonzero, four-point rainbow, and realization hypotheses. The negative
guard retains the explicit no-five hypothesis; the positive guard asserts an
actual five-element subset and injectivity of its triangle coloring.

Expected reports:

- `W08ConicObstruction.no_nineteen_model`
- `W08ConicObstruction.exists_rainbow_five`
- `W08ConicObstructionGuards.impossibility_explicit`
- `W08ConicObstructionGuards.rainbow_five_explicit`

## Source review

The workspace reviewer independently read the complete composition at source
SHA256 `8e924313308a15bd2a9f72cc5cb58dbdb4ca355b04c77a466fd5c435dd334ea5`.
The review checked both directions of image/erase transport, the restricted
injectivity needed for the sum, all eighteen nonzero image values, the actual
imported theorem interfaces, and the expanded conclusions. It found no concrete
mathematical or source-interface blocker. This is source review, not a second
kernel invocation. The exact scanner and request checks also passed.

## Remaining geometric obligations

This helper does not supply a conic, a normalization, or a branch selection. For
the proposed geometric use, separate proofs must:

- Start from the actual same-repository fan-conic equation and exclude its
  degenerate two-line case using general position.
- Construct a distance-preserving coordinate change to `xy = kappa`, with
  `kappa` nonzero, and preserve the original radius predicates.
- Select nineteen points on a common branch and prove injectivity of their
  squared parameters.
- Use the actual circle-radius identification in `W08ConicRadius`, with
  `f(a) = a^2` and `K = kappa^2`, to prove the exact realization hypothesis.
- Derive the four-point rainbow property from the geometric equal-radius
  alternatives and general position.

Those tasks cannot be replaced by the premise of this conditional helper.
The eighteen-point sextic alternative is separately recorded in
`W08EighteenConic-notes.md`; this source uses the nineteen-point quartic route.

`official_checked = false`, `catalog_obligation_closed = false`,
`new_submission = false`, and `independent_kernel_invocation = false`.
