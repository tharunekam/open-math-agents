# Actual affine containers

The corrected standalone candidate is `AffineContainer.lean`, SHA-256
`2e32a88b8546e87a214580c7263017dc5e36875e89cf807843f1adc9667eccdd`.
Its nine new public theorems extend the unchanged 22-theorem translation-normalizer
source. The complete bundle has 31 public theorems and 17 definitions.

For a linear subgroup H, the construction takes its preimage under the linear-part
homomorphism and maps that subgroup into the permutation group. It proves that
membership means exactly an affine formula with translation vector b and linear
part L in H. Every translation belongs, proving transitivity. The kernel of the
linear projection consists of translations and is commutative; the extension
theorem and the explicit surjection then prove that the constructed group is
soluble whenever H is. The finite family indexed by soluble linear subgroups has
cardinality at most that of all linear subgroups.

The independent source review is `resume2-affine-container-review/REVIEW.json`,
SHA-256 `c37cbaef43037245683bcfd99492edd909e1f492342e3796f121fdedd0a4a62e`.
It found one rewrite-order hazard in the final kernel-commutativity calculation.
The corrected proof specializes the two rewrites at their intended arguments.
This is a static source correction, not an observed compiler failure.

The extension and solvability API names were checked in the public documentation
for the already-imported Mathlib dependency:
https://leanprover-community.github.io/mathlib4_docs/Mathlib/GroupTheory/Solvable.html
Current documentation does not establish availability or elaboration in the
pinned verification runtime. Actual compilation and actual axiom reports remain
required. No new library, runtime, workflow, or checker configuration was added.

The numerical linear-subgroup bound, primitive-to-standard coordinates, and this
actual affine family must still be composed into the canonical per-degree cover.
Wreath recursion, orbit-family assembly, and the large-orbit generator input
remain separate obligations. This source is excluded from the current frozen
56-pair verification request.
