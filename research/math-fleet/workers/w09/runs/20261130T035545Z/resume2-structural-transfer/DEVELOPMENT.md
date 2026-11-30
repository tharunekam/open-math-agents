# Exact conditional structural transfer

Project: `tharunekam/open-math-agents` only.

The five new theorem bodies connect the actual same-orbit container count to the literal target H2 statement. The source defines `FinLargeOrbitTupleBound C` using ordinary generating tuples whose subgroup closure equals the actual subgroup, with budget `32*j <= n`. An injective coordinate homomorphism sends the actual large-support image to `Fin n`. Orbit cardinalities are preserved, an ordinary generating tuple lifts through the actual map, and its trivial kernel removes the extra kernel term. Integer division supplies the common tuple length `largeDegree / 32` needed by the count.

`target_H2_of_order_and_large` retains two explicit inputs: the soluble permutation-order estimate, and existence of a cutoff with the ordinary large-orbit generating-tuple bound. The conclusion has the exact H2 quantifiers, preserves arbitrary-sign `g`, and includes degree zero through the reviewed global counting argument. The container-order input now has a separately written and independently reviewed proof, but that bundle has not passed Lean. The large-orbit theorem remains open in the development.

Frozen source: `5bfb79c5b4e737aa7c2f8a3522fc99903a89280eddcd606eab451ccb1b184955`.
Frozen extension: `ee94c54eb0f9bec1bc311608bff2cc1ce77b683ce1fa6f27faebce6f9baf6817`.
Independent review: `94c00607534ca1b10c80e7dfee632d0dbef2d8d20b77553869b46073866c1928`.

The review covered all five theorem bodies, the explicit large-orbit definition, exact four-body assembly, actual image orbit transport, ordinary tuple lifting, the floor budget, empty supports, and alpha-equivalence of the expanded target. It requested no correction. This is a mathematical and source review, not a kernel result. Foundational sources in the dependency bundle require the proof/API repairs diagnosed by actual run `46372248995`; frozen historical bundles are retained unchanged, and any repaired assembly will have a new identity.
