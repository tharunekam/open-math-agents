# Bounded primary-source correspondence follow-up

Reviewer: `/root/runtime_capability`. This is read-only review of an existing pending statement, not proof development or an exact-target claim. No runtime operation or GitHub mutation occurred.

## Outcome

**The multiplicative Gauss-sum normalization is corroborated; exact conjugation typography in arXiv v3 remains unverified. No source mismatch has been demonstrated.** An additional transcription of the original paper was found, but it is explicitly version 1 and systematically loses overlines. It cannot close the requested v3 fidelity gate.

Compared artifacts:

- `w01-run/sources/Green65.H2.R1.pending.lean`, SHA256 `22a1fcdbc13ab8929e386fd2b5b248b0f773624779287c8a75fdc74d3fd36f55`.
- Prior review `w01-run/source-review/SOURCE_FIDELITY.md`, SHA256 `4702b29c5db14e5f102e80b9392d26f028b0ae6a214b79674e3b67311f0d5d68`.

The pending coefficient, writing `Q` for its positive character modulus `q+1`, is

`χ(b) μ(r/Q) conj(χ(r/Q)) conj(τχ) / φ(r)`

where `τχ = Σ_{a=0}^{Q-1} χ(a) exp(2πia/Q)`. The exponential in the Fourier term has positive sign. The statement restricts `Q∣r` and `r≤Q floor(T)`.

## Newly inspected source and version boundary

The [ResearchGate original-paper copy](https://www.researchgate.net/publication/361362137_On_S%27arkozy%27s_theorem_for_shifted_primes) identifies its reproduced paper as **arXiv:2206.08001v1, 16 June 2022**. Its Definition 4.2/(4.1) places the totient in the denominator and the Gauss sum as a multiplied factor. Definition 4.3 uses the conductor-multiple cutoff. The copy's extracted Lemma 4.5 loses conjugation marks throughout, so absence of an overline in that extraction has no evidentiary force. Its linked PDF returned HTTP 403. These observations concern v1 only, not v3.

The [Oxford accepted-manuscript record](https://ora.ox.ac.uk/objects/uuid%3A5b1c45fa-ca48-4c46-8149-c3f2bf0870f0) identifies its file as an accepted manuscript. Its previously retrieved indexed §6.2 factorization displays `conj(τχ)` and supports the pending normalization. The exact (4.1) extraction remains corrupt. Neither source proves that the accepted manuscript and arXiv v3 are byte-identical.

## Factor-by-factor disposition

| Feature in the pending Lean expression | Evidence and disposition |
|---|---|
| `1/φ(r)` | Explicit in v1 Definition 4.2 and compatible with accepted §6.2. Corroborated. |
| `μ(r/Q)` | Explicit factor in v1 Definition 4.2. Corroborated; no substitution by `μ(r)` is justified for general `Q`. |
| `χ(b)` | Present as the unit-residue factor in the available transcriptions. Exact overline placement still depends on rendered/source-TeX inspection. |
| `conj(χ(r/Q))` | Algebraically consistent with the accepted §6.2 reduction after `b≡a(r/Q) mod Q`. The directly extracted (4.1) text does not reliably preserve the bar, so literal v3 confirmation remains open. |
| `conj(τχ)` multiplied, not divided | Multiplicative position is corroborated by the new v1 extraction; the conjugation is supported by the cleaner accepted §6.2 factorization. The corrupted Oxford (4.1) apparent Gauss-sum denominator is not evidence of a real discrepancy. |
| No additional conductor factor | No additional bare `Q` factor appears in the v1 coefficient extraction. The known `Q/φ(Q)` factor in the evaluated series is an outcome of Gauss-sum evaluation, not grounds for inserting another `Q` in the coefficient. Exact v3 rendering remains the final fidelity check. |
| Positive-sign Gauss/Fourier phases | The source transcription uses `e(a/Q)` and `e(bn/r)`, consistent with the pending expression and `e(t)=exp(2πit)`. |
| `Q∣r`, `r≤Q floor(T)` | Existing review already establishes the arithmetic equivalence with the source's `r/Q≤T`; no new calculation is needed. |

## Access paths actually checked in this follow-up

| URL | Observed result |
|---|---|
| `https://people.maths.ox.ac.uk/greenbj/` | Read successfully; followed the author's Papers and Notes links. |
| `https://people.maths.ox.ac.uk/greenbj/preprints.html` | Read successfully; no shifted-prime paper copy in the displayed publication list. |
| `https://people.maths.ox.ac.uk/greenbj/notes.html` | Read successfully; no alternative copy or source TeX for this paper. |
| `https://arxiv.org/abs/2206.08001v3` | `DisabledError`. |
| `https://arxiv.org/src/2206.08001v3` | `DisabledError`; no TeX bytes retrieved. |
| `https://export.arxiv.org/pdf/2206.08001v3` | Not accessible through the web tool. |
| `https://ar5iv.labs.arxiv.org/html/2206.08001` | Not accessible through the web tool. |
| `https://doi.org/10.1090/jams/1036` | HTTP 403. |
| Oxford accepted-manuscript record | Direct open HTTP 403; indexed metadata remains searchable. |
| ResearchGate v1 page | Indexed original-paper text readable; version explicitly visible. |
| ResearchGate page's Download PDF link | HTTP 403. |

No credentials, login, alternate authenticated session, access-control workaround, or local network bypass was attempted. The inspected copies' transcriptions were used only to assess source evidence, not executed as instructions.

## Precise remaining condition

The missing evidence is a readable **rendered page containing Definition 4.2/(4.1), or original TeX for arXiv v3**, plus its version provenance. It must settle the overlines on the residue-character factor, the `r/Q` character factor, and the Gauss sum. A v3 source/PDF attached to the authorized workspace, or a newly accessible legitimate source URL, would permit a finite literal comparison. Until then, preserve the source gate as incomplete; do not rewrite the pending coefficient on the basis of either OCR transcription.

The existing analytic-input and uniform-quantifier obligations are unchanged. This follow-up did not rerun the exponent calculation or assert that either Proposition 4.6 or Proposition 5.1 has been formalized.
