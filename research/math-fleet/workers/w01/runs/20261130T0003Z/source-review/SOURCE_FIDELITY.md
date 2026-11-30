# Independent source and argument review

Reviewer: `/root/runtime_capability`. Scope: read-only review of existing material; no target claim, new proof development, Lean execution, official check, or submission.

## Reviewed bytes and verdict

- `sources/Green65.H2.R1.pending.lean`: SHA256 `22a1fcdbc13ab8929e386fd2b5b248b0f773624779287c8a75fdc74d3fd36f55`.
- `sources/previous-research.md`: SHA256 `fdb9edaf6858d34ef2668d0a5fcd2d2e64f44149d31e213be88ec9b899d87645`.
- Existing AbelPrefix helper used for comparison only; its previous independent kernel verification was not repeated.

The existing capped-Abel argument is mathematically coherent **conditional on the precise analytic inputs below and on identification of the formal sharp approximant with the source definition**. No exponent or indexing counterexample was found. This is not an approval of a completed Green65 proof. Uniform Fourier approximation and zero-density estimates have not been supplied as verified Lean theorems; the exact arXiv-v3 source comparison also remains incomplete.

## Primary-source access and limits

The exact requested arXiv PDF URL, <https://arxiv.org/pdf/2206.08001v3>, returned `DisabledError` through the available web reader. I did not obtain those bytes.

I instead consulted the author's accepted manuscript in Oxford's institutional repository: [record](https://ora.ox.ac.uk/objects/uuid%3A5b1c45fa-ca48-4c46-8149-c3f2bf0870f0), [manuscript](https://ora.ox.ac.uk/objects/uuid%3A5b1c45fa-ca48-4c46-8149-c3f2bf0870f0/files/sgf06g4539). The indexed text was readable through search/find/open. Direct PDF retrieval and page screenshots returned HTTP 403. It was therefore not possible to establish byte identity with arXiv v3 or to inspect ambiguous mathematical typography visually.

Source facts used: Definition 4.1 counts zeros with their multiplicities for each primitive character; Definition 4.3 restricts the conductor multiples by `r/q ≤ Q`; Definition 4.4 uses positive integer arguments. Proposition 4.6 provides both von Mangoldt and prime-restricted Fourier approximation under `Q ≤ N^σ₀`, `σ₀ ≤ 1/9`, uniformly in frequency. Proposition 5.1 counts multiplicity with exponent `8(1−α)`. The paper's global notation allows an `N^o(1)` loss. Lemma 15.2 concerns the particular constructed product and selected scale, rather than an independently quantified arbitrary trigonometric polynomial at every admissible scale. Relevant locations: §§2.2, 4, 5.1, 6.2 and 15.2, especially (4.1)–(4.6), (5.1), (6.6), (15.5)–(15.9).

### Conjugation caution

The indexed transcription of (4.1) is visibly corrupt: it spuriously repeats character factors and renders a Gauss-sum denominator incompatible with the nearby coefficient estimate. It must not be treated as evidence that the Lean coefficient is wrong. The cleaner factorization in the proof of Lemma 6.2 has a conjugated Gauss sum and is consistent with the pending expression. This corroborates the intended convention but does not replace an exact rendered-source check of (4.1).

## Definition-level assessment of the pending Lean statement

| Item | Assessment |
|---|---|
| Modulus enumeration | `q ∈ range floor(T)` and characters modulo `q+1` enumerate precisely positive moduli through `floor(T)`. Primitivity is essential; otherwise the same primitive L-function could be counted through induced characters. |
| Conductor truncation | With `Q=q+1>0` and `Q∣r`, write `r=Qk`. Then `r≤Q floor(T)` is equivalent to `1≤k≤floor(T)`, hence to `k≤T` for positive integer `k`. There is no missing factor of `Q` and no floor error. |
| Gauss-sum range | Summing a character over every residue in `range Q` agrees with summing over units only after using its vanishing on nonunits. The modulus-one case must respect the trivial-ring convention rather than assume its sole residue is a nonunit. |
| Character factors | The implemented coefficient uses `χ b`, `μ(r/Q)`, `conj(χ(r/Q))`, `conj(τχ)` and `1/φ(r)`. The signs and conjugations are algebraically consistent with the conjugated-character interpretation of the Fourier series. Exact (4.1) typography remains a source-check condition, not a demonstrated defect. |
| Multiplicities | A nested sum over primitive characters and distinct zero locations, weighted by finite analytic order, is the correct structure. Equal complex zero locations belonging to different primitive characters must not be deduplicated. |
| Analytic-order totalization | `analyticOrderAt ... .toNat` is not automatically multiplicity. One must prove analyticity at actual zeros, finite order, and that the function is not locally identically zero. For this exact primitive-character sum, `1` is not a zero index; the pinned-source argument below removes the proposed pole-order subtask. Merely proving the set of zero locations finite does not establish the remaining multiplicity facts. |
| Finsum semantics | Use Mathlib's existing `DirichletCharacter.fintype` for finite primitive-character support and establish finite zero support before treating `∑ᶠ` as the paper's finite multiset sum. An infinite-support finsum's totalized value cannot stand in for the analytic sum. |
| Real part | `Λs` is explicitly real. To import the exact paper theorem, either establish the full complex expression's real-valuedness, including conjugation invariance of multiplicities, or justify precisely the real-part Fourier comparison used. Taking the real part of a coefficient before multiplying by a complex phase is not the same as taking the real part of the phased coefficient. |
| Argument zero | The Lean specification assigns a value at every natural `m`, including zero; the source definition is used at positive arguments. The H2 conclusion uses `m=n+1≥2`, so no assertion about a complex power at zero is needed for that conclusion. |
| Shift | The target is genuinely shifted: `Λ′(n+1)−Λs(n+1)` on `1≤n≤N`. An unshifted source equation cannot be substituted literally. The existing notes explicitly account for the shift. |

### Reconciliation of the pole-index question

The independent pinned-Mathlib review in `../reviews/abel_zero_support_review.json`, finding F4, establishes a source-level simplification that supersedes the earlier research note's pole-order plan. For a primitive character of positive modulus, `LFunction(1)≠0`: a nontrivial character uses `DirichletCharacter.LFunction_apply_one_ne_zero`; for a trivial primitive character, `conductor_one` and `IsPrimitive` force modulus one, after which `LFunction_modOne_eq` and `riemannZeta_one_ne_zero` apply. Consequently the exact pending zero-index set never contains `1`. No separate proof of `analyticOrderAt = 0` at the pole is needed for that sum. Transport across the modulus equality and the exclusion lemma have not been compiled in this session; this is source-reviewed correspondence, not a new kernel check. Finding F5 also identifies the existing finite-character instance, so character finiteness is library integration rather than a missing substantial theorem.

## Quantifiers that the analytic inputs must satisfy

The following are a review specification for the missing inputs, not newly proved results.

For the existing prefix argument, the usable Fourier estimate must have the order

`∀ δ>0, ∃ Cδ≥0, ∃ Lδ, ∀ integer L≥Lδ, ∀ real T, 1≤T≤L^(1/48), ∀ real η, ...`,

with the conclusion

`|Σ_{j=1}^L (Λ′(j)−Λsharp_T(j)) exp(2πiηj)| ≤ Cδ L^(1+δ) T^(−1/6)`.

The constant and threshold must be independent of `T` and `η`. A theorem for each fixed `T` with a threshold depending on `T` is inadequate, because `T` varies with the ambient `N`. A theorem only at one selected good scale is also inadequate. Frequencies in `R/Z` can cover all real frequencies only through the integer-periodicity identity for these sums.

The count needed by the notes is

`∃ C≥0, ∀ T≥1, Σ_{Q≤T} Σ_{primitive χ mod Q} Σ_{ρ in the specified region} multiplicity(χ,ρ) ≤ C T^(1/6)`.

This uses `α=47/48`, so `8(1−α)=1/6`. If the eventually available formal zero-density theorem assumes `T≥2`, the bounded interval `1≤T≤2` needs its own argument. Inclusion of zero sets into the set at `max(2,T)` can extend the count with a fixed factor; it does not authorize changing the sharp approximant from parameter `T` to parameter `2` in the Fourier estimate. The indexed statement of Proposition 5.1 did not expose a separate explicit lower threshold, so this should be checked against the eventual exact theorem.

The H2 quantifiers require one `D` and one eventual threshold for each `ε`, uniformly in `T`, the finite frequency set, coefficients, and `θ`. This is a stronger, more general formulation than merely quoting Lemma 15.2 for Green's constructed factors. The capped argument can supply this extension conditionally; the citation alone cannot.

## Assessment of the existing capped-Abel calculation

This section checks the argument already in `previous-research.md` without changing its route.

1. **Crude pointwise estimate.** For each positive modulus `Q`, each term in the Gauss sum has norm at most one, giving the recorded bound `|τχ|≤Q`. At a fixed positive multiple `r` of `Q`, there are `φ(r)` unit residues and the coefficient denominator cancels that count. There are `floor(T)` allowed multiples. Thus the recorded `|Fχ,T(m)|≤Q floor(T)≤T²` is valid provided the stated character-norm facts have been proved. This bound needs no sharp Gauss-sum evaluation.

2. **Correction sum.** At positive `m`, `Re ρ≤1` gives `|m^(ρ−1)|≤1`. Summing the preceding bound with multiplicities and the required count yields `O(T+T^(13/6))`, hence `O(T³)` for `T≥1`. This estimate must not be claimed from zero-support finiteness alone. It depends substantively on zero density and finite analytic orders. The pole is excluded from the exact primitive-character zero-index set by the pinned-source nonvanishing argument above; a pole-order-zero proof is unnecessary.

3. **Coefficient norm.** For `A=Σα |bα|`, the finite expansion gives `|f(n)|≤A`. Multiplying by cosine and expanding real parts uses coefficients of total absolute mass at most `A`; coincident frequencies can only reduce the bound after collection. No loss depending on the number of frequencies is needed. The zero case `A=0` is harmless.

4. **Prefix length and shift.** The existing `a_i` uses `E_T(i+2) f(i+1) cos(2πθ(i+1))`. Its first `k` terms correspond to `n=1,...,k`, hence to `j=2,...,k+1`. For a frequency `η`, reindexing gives a length-`k+1` exponential prefix minus the `j=1` term, multiplied by a unit-modulus phase. The length is `k+1`, not `k`. The notes use this length correctly. For `k≥ceil(sqrt(N))`, `T≤N^(1/120)≤(k+1)^(1/48)`. The source threshold for the shorter prefix must also hold uniformly; eventual `N` can ensure this once the Fourier theorem has the quantifier order above.

5. **Endpoint absorption.** The extra `E_T(1)` has the same crude `O(T³)` estimate. Comparing it with `k T^(−1/6)` amounts to `T^(19/6)≤k`. The displayed restrictions imply `T^(19/6)≤N^(19/720)≤sqrt(N)≤k`. The endpoint is therefore absorbable; omitting it without this comparison would be a gap.

6. **Weights and integer rounding.** With sufficiently large `N`, `Y=N/(2 log N)>0`. The sequence at indices `i+1` is nonnegative and antitone. The claimed mass bound follows from `exp(−x)≤1` and the reciprocal-square-root sum. The integer choice `m=ceil(sqrt(N))` changes the early-block estimate only by a constant because `m≤sqrt(N)+1≤2sqrt(N)` for `N≥1`. Both the sentinel value and the global monotonicity hypotheses of the existing helper still need formal instantiation.

7. **Exponents.** The conditional bound has terms `A N^(1+δ) T^(−1/6)` and `A N^(3/4+δ) T³`. Absorbing the latter into the former requires `N^(3/4)T^(19/6)≤N`. The maximum exponent is `3/4+19/720=559/720<1`, as asserted. Since `T≥1`, the stronger factor `T^(−1/6)` implies the requested `T^(−1/12)`. The `N^δ` allowance must be chosen within the final `ε` budget after accounting for any other losses in the eventual formal inputs.

## Actual unresolved issues and restart conditions

- Exact rendered arXiv-v3 comparison, especially (4.1), remains unavailable in this session. Accepted-manuscript indexed text is supporting evidence only; it is not a byte-verified replacement for v3.
- Formal source correspondence for primitive characters, finite zero sums, multiplicity, and the real part remains unproved in the inspected material. The pinned-source exclusion of `1` from the exact primitive-character zero-index set still needs Lean integration, but there is no separate pole-order obligation.
- The uniform Fourier and zero-density inputs remain substantial missing mathematics in Lean. They cannot be introduced as axioms, hidden assumptions, or newly invented substitute obligations and then counted as completion of H2.
- The pending H2 reduction is only a proposed statement until catalog/merge eligibility is independently established.
- The original finite helper establishes a transfer inequality; it does not discharge the preceding inputs. Its existing kernel verification does not promote this source review to a verified exact target.

The next valid review milestone is an exact pinned artifact supplying the analytic inputs and correspondence, followed by a source comparison against an accessible exact source and an independent review of the same compiled bytes. No new theorem or submission has been certified by this review.
