# Independent standard-coordinate and prime-power review

Reviewer: `/root`; author: `/root/counting_formalization`.

## Verdict

Pass for ordinary mathematics and Lean source review; no correction requested.
Compilation and actual axiom reports remain outstanding. The review covers the
15 standard-coordinate lemmas, three prime-power presentation lemmas, and final
primitive-to-standard composition. It also verifies that the three component
bodies each occur exactly once in the full 46-public-theorem bundle.

## Frozen inputs

- `StandardAffineCoordinates.lean`: SHA-256
  `8a1abb2838ed24ef0a00ef614d1b44d3be8b0056e6d14009d70d6976ccca0cbc`.
- `PrimePowerPresentation.lean`: SHA-256
  `fec4bf0d94efbd0c29a801a35166a58b01246b083bb6bd34aa8c03be1718ce81`.
- `PrimitiveStandardAffine.lean`: SHA-256
  `f3616df9ca84023a7b22951303defff12d71cb16933917b74ee99e463a39a7d5`.
- Its primitive component remains the previously reviewed corrected source at
  `d81532194c8499f4b465180db840a9d2c404ba6564c1dec43db0a66ad2045205`.

## Conjugacy and counting

The conjugated linear automorphism is c composed with A composed with c inverse.
The homomorphism multiplication order is correct for function composition. Its
injectivity follows by evaluating at c(x) and cancelling c; the displayed inverse
conjugation proves surjectivity. The induced subgroup-map injection and
surjection are proved from witnesses, including both subgroup inclusions. The
resulting subgroup-cardinality equality therefore counts the actual transported
subgroups, without assuming that equality or multiplying by the number of bases.
It is valid even without a finiteness assumption, as an equality induced by an
equivalence rather than an informal comparison of infinite cardinalities.

The transported point-coordinate map has domain W and is e composed with c
inverse. Its inverse is c composed with e inverse. The proof transports both the
translation vector and the linear part in the same direction, using linearity
for the affine sum. Equality of the new joint parameters recovers equality of
the old pair, so faithfulness is retained. Solvability of the linear image follows
from the surjective range restriction of the transported homomorphism. No claim
that the linear part alone is faithful appears.

## Fixed standard model

The basis map has codomain `Fin (Module.finrank F V) → F`. It is chosen once by
the library basis construction and is not added to the finite family index.
The generic theorem states finite dimensionality explicitly. The final primitive
composition obtains positive dimension from the already reviewed primitive
result, installs finite dimensionality from that positivity, and then applies the
generic transport. It retains the exact prime-power degree formula, positive
dimension, basepoint formula, joint parameter injection, and soluble linear image.

The final theorem derives its original affine representation from the concrete
finite nontrivial primitive soluble action. It assumes neither a supplied normal
elementary-abelian subgroup nor standard coordinates. Its primitivity predicate
is the explicit invariant-setoid predicate already reviewed in the primitive
component; an equivalence with another library action predicate is not asserted.

## Prime-power uniqueness

For positive d, the proof explicitly shows that p divides p^d. Equality with q^e
and prime divisibility of a power then give p dividing q. Since q is prime and p
is not one, this forces p=q. Strict monotonicity of powers with base p>1 gives
both exponent inequalities, hence d=e. The input predicates state primality and
positivity for both presentations. The induced degree map on positive prime-power
data is injective, so its fiber over any degree is a subsingleton. No enumeration,
choice of factorization, or extra number of presentations is assumed.

## Provenance and limits

I checked the actual saved sources and exact component-body inclusion. The
author's API evidence identifies current official Mathlib documentation for the
already-imported public dependency. That evidence does not certify the pinned
runtime; exact elaboration, typeclass inference, and the API aliases must still
be checked there. No compiler run or actual axiom report is claimed by this review.

The project repository remains `tharunekam/open-math-agents`. This review used
the staged sources and previously reviewed same-repository primitive/affine
components. No other project repository or proprietary input was used.

The next integration is to place the transported action inside the actual affine
overgroup of its linear image, choose the unique prime-power model for each
degree, and combine that coverage with the numerical linear-subgroup bound.
Uniform block transport, minimal-block recursion, labelled orbit-family cover,
and the large-orbit generator theorem remain separate obligations. The current
56-pair verification request is unchanged.
