# A086811: reconcile the sign claim before using it

Research scope: `tharunekam/open-math-agents` only. This note concerns public mathematical literature; it imports no private project material. Observation date: 2026-11-30 UTC.

## What is supported

The independently reviewed integrality proof in the preceding w07 checkpoint remains valid. The full catalogue statement also asks for nonnegativity, and the integrality proof does not establish that conjunct.

Gallot, Moree and Hommersom's published 2011 paper lists `0 <= e(k) <= 1/2` as open problem P5 in Section 10, page 204. The same paper separately attributes the integrality of the scaled quantity to Gong. These are distinct claims. Its divisor-average formula identifies the catalogue's rational `b(n,q)` with `e(n) * n * product_{p<=n}(p+1)`; the scaling factor is positive. Thus a proof of the required sign of the mean would indeed settle the sign of `b`, but integrality alone does not.

## The later survey cannot currently close the gap

Sanna's survey, arXiv:2111.04034v2, Section 9 (printed page 14, PDF page 16), attributes a strictly positive rational `e_j` for every `j >= 1` to Möller (1970). The inequality was inspected in the rendered PDF, so this is not merely a text-extraction error. The author's institution-hosted accepted manuscript has the same assertion.

This wording is inconsistent at `j=1`, where the mean is zero. It also conflicts with the 2011 paper's explicit treatment of the sign bound as a conjecture. This is evidence of a source discrepancy, not a proof that nonnegativity for all `j >= 2` is false. An apparent survey typo cannot serve as a replacement for the missing argument.

The original Möller article was identified at the publisher and in the Göttingen digitization catalogue. The publisher offered subscription access; the available web reader did not yield the article's full text through the digitization reference. No paywall was bypassed, and no assertion about having checked Möller's original proof is made. The exact correction to the survey remains unconfirmed.

## Working decision

Keep `nonnegativity_proved = false`. Continue the direct sign investigation and preserve any genuinely sufficient intermediate theorem separately. Do not promote the later survey sentence, bounded numerical positivity, or the known integrality theorem into a full-target proof. Reopen the literature route if the original article, an erratum, or a complete later positivity proof becomes available.

## Public references

- Gallot, Moree and Hommersom, *Value distribution of cyclotomic polynomial coefficients*, Uniform Distribution Theory 6 (2011), 177–206: https://pcwww.liv.ac.uk/~karpenk/JournalUDT/vol06/no2/13GaMoHo11-2.pdf . Theorem 4 gives the average formula; Section 10, P5 and the concluding Remark separate sign and integrality.
- Carlo Sanna, *A Survey on Coefficients of Cyclotomic Polynomials*, arXiv:2111.04034v2: https://arxiv.org/pdf/2111.04034 . Section 9, printed page 14. The institutional accepted manuscript is https://iris.polito.it/retrieve/handle/11583/2962581/579700 .
- Herbert Möller, *Über die i-ten Koeffizienten der Kreisteilungspolynome*, Mathematische Annalen 188 (1970), 26–38: https://link.springer.com/article/10.1007/BF01435412 . Digitization catalogue: https://gdz.sub.uni-goettingen.de/id/PPN235181684_0188 ; article identifier `GDZPPN002303388`.

This note records retrieval and a conservative mathematical decision. It is not an exhaustive proof of the current literature's status and does not claim mathematical novelty.
