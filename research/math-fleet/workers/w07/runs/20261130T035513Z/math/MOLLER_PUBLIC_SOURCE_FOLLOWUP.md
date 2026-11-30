# Möller source follow-up: public digitization retrieval boundary

Date: 2026-11-30 UTC. This is a bounded follow-up to
`SIGN_SOURCE_AMBIGUITY.md`; that frozen note and the successful Lean sources
remain unchanged. Project scope is `tharunekam/open-math-agents`. No remote
project changes or person-directed messages were made.

## Result

**No new usable primary proof of the lower bound was recovered.** The separate
historical status of nonnegativity for indices at least two remains unresolved
by the sources this work has actually read. This is a retrieval limit, not a
claim that the lower bound is globally open or that no public copy exists.

The precise remaining mathematical question is still whether the original
Möller article proves positivity or nonnegativity of its coefficient mean for
every index at least two. The already-read GMH2011 open conjunction does not
answer that question component by component. The Sanna survey's assertion at
all indices at least one has a boundary error, but the error alone does not
determine the correct statement for indices at least two.

## Previously established access boundary

The original article is Herbert Möller, *Über die i-ten Koeffizienten der
Kreisteilungspolynome*, *Mathematische Annalen* 188 (1970), 26–38,
[DOI 10.1007/BF01435412](https://link.springer.com/article/10.1007/BF01435412).
The prior investigation read the publisher record but encountered paid or
institutional access for the article text. This follow-up did not retry or
work around that restriction.

## Concrete public route checked in this follow-up

The official Göttingen digitization catalogue has the volume identifier
`PPN235181684_0188` and the article identifier `GDZPPN002303388`.
The indexed official [volume record](https://gdz.sub.uni-goettingen.de/id/PPN235181684_0188)
advertises image downloads, a PDF download, individual-element PDFs, an IIIF
manifest, and METS metadata. It identifies the library as the provider and
gives the digitization date as 2001-04-24.

The following bounded retrievals did not yield the article or its page images:

| Route | Observed result |
|---|---|
| [Legacy article resolver](https://gdz.sub.uni-goettingen.de/dms/resolveppn/?PPN=GDZPPN002303388) | The web reader reported that the URL was not accessible. |
| [Institutional article PURL](https://resolver.sub.uni-goettingen.de/purl?GDZPPN002303388) | The web reader reported that the URL was not accessible. |
| [Article identifier page](https://gdz.sub.uni-goettingen.de/id/GDZPPN002303388) | The web reader reported that the URL was not accessible. |
| Official volume page | The live read exposed only the surrounding page shell; the search-index rendering supplied catalogue/export metadata. |
| [Advertised METS metadata](https://gdz.sub.uni-goettingen.de/mets/PPN235181684_0188.mets.xml) | The web reader reported that the URL was not accessible. |
| [Institutional IIIF endpoint candidate](https://manifests.sub.uni-goettingen.de/iiif/presentation/PPN235181684_0188/manifest) | The web reader reported that the URL was not accessible. This endpoint was a candidate based on the institutional IIIF URL convention; its exact target was not recovered from the live page. |

These reader errors did not identify an authentication or payment condition.
They therefore must not be reported as evidence that the library's scans are
restricted. Likewise, the catalogue's label *Volltext nicht verfügbar* does
not establish that page images are unavailable; it concerns the full-text
transcription field. No article page was read through this route.

Exact-title and exact-identifier searches, including targeted EuDML and
author-institution checks, returned bibliographic references and the existing
catalogue route but no usable author manuscript or article scan. This was
not a new broad search over the sign literature. No access control was
bypassed, and no unverified scan or secondary assertion was substituted for
the missing primary argument.

## Stopping decision

Stop this bounded lookup at the public reader/metadata boundary. A future
reopening would require a readable, legitimately supplied original scan,
an author manuscript, an explicit correction, or a later primary proof with
the needed quantifiers. Until then, keep the claim restricted to what this
work establishes: all-index integrality is kernel checked; general
nonnegativity has not been established here.
