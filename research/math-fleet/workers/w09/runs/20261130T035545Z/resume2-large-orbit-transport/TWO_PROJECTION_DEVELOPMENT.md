# Two-projection recurrence integration

## Frozen extension

TwoProjectionCertificate.lean has SHA-256 8e8bbf59dda4e8cd9f31f658e88e27550ebea55ef7fe1c1ae55b8ae53f75c45b and 33,915 bytes. It is exactly the frozen 30,959-byte NormalSeriesTransport.lean plus TwoProjectionCertificate.inc, SHA-256 9d1a6da196fd088e7711d4bb567d1e2e98ebcb7e33ee0a5219882298037f3d47 and 2,956 bytes.

The extension has three new public theorems and one definition; the full source has forty-two public theorem bodies. This is an uncompiled source candidate. The unchanged helper source policy passes, but no kernel acceptance or axiom report has been observed. No core transport bytes or existing verification requests were modified.

## Concrete statement

Let pi:G->A and rho:G->B be group homomorphisms, jointly faithful in the sense that g is determined by the pair (pi(g),rho(g)). The output consumes two actual finite certificates:

- A bottom-to-top certificate of cost a in the first actual image pi.range.
- A certificate of cost b, in ambient group rho.range, from bottom to the actual image of ker(pi) under rho.rangeRestrict.

It produces a bottom-to-top certificate for G of exactly cost a+b, and therefore an ordinary tuple x:Fin(a+b)->G whose range generates G.

Both original codomains may be larger than their images. The statement never assumes surjectivity onto A or B. The only surjectivity invoked is the proved surjectivity of each range-restricted map.

## Proof of the recurrence glue

First, kernel_normal_explicit proves normality of ker(pi) by applying pi to a conjugate and using the kernel equation.

Next, second_projection_injective_on_first_kernel proves that rho is injective on ker(pi). If g,h lie in this kernel and have the same second projection, their first projections are both the identity. Joint faithfulness then gives g=h. Passing to rho.range merely adds subtype information and changes no element equality.

The injective-normal-image transport of the core milestone therefore turns the second input into a certificate from bottom to ker(pi), in the full ambient group G, at cost b. Its normal conjugate generation remains relative to G; no ordinary generating bound for ker(pi) is asserted.

Finally, certificateOfKernelAndRange pulls back the first image's certificate to a certificate from ker(pi) to G, and concatenates it with the just-constructed kernel certificate. The constructor indices give exactly a+b. The previously reviewed augmentation theorem extracts an ordinary generating tuple for the whole group.

## Intended orbit-induction instantiation

For an intransitive permutation group, the first projection can record the action on previously processed orbits and the second projection the action on one remaining orbit. Together these actions must determine the original permutation on the domain being considered. That joint-faithfulness premise is explicit here and must be discharged by the actual orbit-coordinate construction.

The required second input is a normal-subgroup certificate in the transitive second orbit image. It is not an ordinary generator-count statement for that normal subgroup. This distinction is what permits the module-generated layer cost to be used safely.

Repeated application adds the actual finite costs. This extension supplies the two-piece composition step; it does not itself construct the orbit partition, prove the quantitative module theorem, or assign a short certificate to every orbit image.

## Verification boundary

The source uses explicit subtype equalities and actual homomorphism kernels, with no finite-cardinality or surjectivity shortcut. Independent source/math review passed without corrections and is bound in TWO_PROJECTION_MANIFEST.json. Actual pinned Lean elaboration remains necessary for the subtype coercions and certificate applications.

Future exact-type guards should include the constructive certificate-returning definitions as well as the Prop-valued theorems; those definitions carry the endpoint and exact-cost interfaces.
