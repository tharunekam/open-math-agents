# Explicit finite normal-series certificates

## Outcome and status

`NormalSeriesTupleCertificate.lean` is a complete source candidate with 20 public proof bodies: the two previously reviewed one-layer lemmas, preserved byte for byte, and 18 new lemmas. It is not compiled or kernel-accepted. Root independent mathematical and source review passed without corrections; its exact report is bound in MANIFEST.json. This review does not establish compilation or kernel acceptance. No existing helper, request, target, or remote branch was changed.

The bundle is exactly the frozen `AbelianLayerAugmentation.lean` followed by `NormalSeriesTupleCertificate.inc`. There is one `import Mathlib` and one copy of the reviewed base. `SOURCE_PREFLIGHT.json` binds the exact bytes and records the unchanged helper adapter's lexical policy check. This does not verify elaboration or axioms.

## Data and mathematical meaning

`AbelianLayer L K` records normality of both endpoints in the ambient group, `L <= K`, a natural length, an actual `Fin length` tuple in `K`, all K-commutators lying in L, and generation of K modulo L by the ambient-group conjugates of that tuple. The last condition is a concrete subgroup-closure assertion, not an ordinary-rank hypothesis.

`Certificate L K c` is a finite recursive chain. Its reflexive constructor requires the repeated endpoint to be normal and has cost zero. Its step constructor stores one top layer and a lower certificate. The cost index is exactly the top tuple length plus the lower cost. Endpoint normality and inclusion are proved explicitly.

`Certificate.augment` descends this chain. Starting with `H join K = top`, it returns an actual tuple `x : Fin c -> G` such that `(H join closure(range x)) join L = top`. Each iteration uses the reviewed abelian-layer argument. The output tuple is made by the explicit `append` function; `closure_append` proves the exact join equality.

For a certificate from bottom to top, this gives an ordinary generating tuple of exactly length c. For a certificate from bottom to a proper normal subgroup K, the result is augmentation of a supplement of K. It does not claim that this tuple ordinarily generates K itself. That stronger claim would be false for a wreath-product base.

`Certificate.concat` composes a lower certificate of cost a and an upper certificate of cost b into a certificate of cost b+a. This order follows the top-first tuple assembly. It is an equality of actual natural lengths, not an upper estimate.

## Product and kernel bridges

The normal-product factorization is proved by constructing the subgroup of products h*k. Multiplication uses

`(h1*k1)*(h2*k2) = (h1*h2)*((h2^(-1)*k1*h2)*k2)`.

Inversion uses

`(h*k)^(-1) = h^(-1)*(h*k^(-1)*h^(-1))`.

Normality supplies the conjugate memberships, giving the needed factorization for every member of `H join K`. Consequently the one-layer result can be used directly from normality and a join supplement.

For a homomorphism pi, image coverage by H gives `g=h*(h^(-1)*g)` with the second factor in `ker pi`. The two final theorems combine a kernel certificate of cost c with an ordinary image tuple of length m, returning an ordinary ambient tuple of length exactly m+c. One version accepts existing lifts; the other chooses actual preimages of the image tuple. Both use the actual range of pi, so there is no unnecessary surjectivity-to-codomain hypothesis and no hidden finite-generation or solubility instance.

## Boundary cases

- Empty certificates are supported, with cost zero and a normal repeated endpoint.
- Empty layer tuples and zero-length concatenation are allowed; no nonempty-index assumption is used.
- The empty tuple's closure is proved to be bottom.
- A full zero-cost certificate would force a trivial ambient group through the proved augmentation result; no nontrivial group is assumed to have one.
- The ambient group and codomain need not be finite. The series and stored tuples are finite by construction.
- Arbitrary universes of the ambient group and kernel-map codomain are retained.

## Provenance and API confidence

The source uses previously read same-repository patterns: explicit subgroup membership witnesses and image lifting from `KernelLiftCounting.lean`, finite tuple case handling from the generator/padding helpers, and `hN.conj_mem element membership conjugator` from `TranslationNormalizerAffine.lean` and the cached H3 source. No new external repository or dependency source was read. The explicit tuple append avoids depending on a named finite-sum equivalence.

Compiler obligations remain for dependent induction over the cost-indexed certificate, structure elaboration, and simplification of the explicit finite-index append. The source is manually reasoned and policy-checked only; these are not reported as runtime acceptance.

## Remaining work outside this candidate

This file does not construct short layer tuples from a representation-theoretic estimate. It does not construct the actual minimal-block kernel filtration, prove the induced-module generator theorem, or transport a full certificate through an arbitrary equivariant kernel isomorphism. Its proved kernel-image lifting theorem does provide the ordinary-generator assembly once an actual kernel certificate is available. The separate 256-arithmetic candidate and all existing verification requests remain untouched.
