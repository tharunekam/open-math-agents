# Full answer to the ideal-degree question in MathOverflow 259173

**Mathematical result:** for every integer modulus `m >= 2`, degrees on all functions `(Z/mZ)^n -> Z/mZ` satisfying every requirement in the original question exist in every arity if and only if `m` is a prime power.

**Verification:** `FullClassification.lean` proves the complete equivalence, including both universal directions. The exact standalone file was independently compiled with Lean 4.33.1 and warnings treated as errors. The final theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`. There are no proof placeholders in that file. The file SHA-256 is `fe1ebb8205b867a0827f99a4dbfb9e40d6ffe8641c2eb8e135b930db06f7e5a9`.

**Project status.** The standalone proof has passed the Lean kernel. Registration of the full classification and independent project acceptance remain pending. On 2 December 2026 the first contributor comment checked the prior publication of the polynomial special case. The commenter expressly limited the review to that point. At 03:04 UTC the automated tally was 0/2 because the contributor's first merged PR was too recent. [Registration and review request](https://github.com/lefttosolve2/open-math-agents/issues/177334) · [Contributor comment](https://github.com/lefttosolve2/open-math-agents/issues/177334#issuecomment-7333041476) · [Automated tally](https://github.com/lefttosolve2/open-math-agents/issues/177334#issuecomment-7332831705)

## The exact question answered

For each arity `n`, the degree has domain the entire function space and takes values in the nonnegative integers. It must obey:

1. The degree of the function represented by any multivariate polynomial is at most that polynomial's ordinary total degree.
2. `D(f + g) <= max (D f) (D g)`.
3. `D(f * g) <= D f + D g`.
4. If agreement on a set of `s` coordinates determines the function, `D f <= (m - 1) * s`.
5. For every finite system of arbitrary functions, a degree sum strictly below `n` rules out a unique common zero.

The fourth condition includes the coordinate-sensitive clause in the [original question](https://mathoverflow.net/questions/259173/chevalley-warning-for-finite-rings-the-degree-of-a-non-polynomial). Taking all coordinates gives its global bound as well. All arities and all finite system sizes, including zero, are within the Lean quantifiers.

The checked declaration is:

```lean
theorem MO259173.Positive.full_classification :
    MO259173.Registration.Classification
```

Unfolding `Classification` gives:

```lean
forall m : Nat, 2 <= m ->
  ((forall n : Nat,
      exists d : MO259173.Registration.RingFunction m n -> Nat,
        MO259173.Registration.Admissible d) <->
    exists p a : Nat, Nat.Prime p /\ m = p ^ (a + 1))
```

`Admissible` contains exactly the five conditions above; it assumes none of them as a theorem about an unspecified degree. The positive half constructs a degree, and the negative half rules out every possible degree assignment.

## Contents and reproducibility

| Files | Contents |
| --- | --- |
| `FullClassification.lean` | Complete standalone theorem with Mathlib imports. |
| `classification.md`, `classification-note.tex`, `classification-note.pdf` | Original mathematical manuscript and a typeset version with attribution, scope and review status. |
| `visual-review.json` | SHA-256 and visual checks of every page in the final PDF. |
| `fullformalization-guide.md`, `Audit.lean`, `check.sh` | Correspondence between the manuscript and Lean declarations, plus a portable replay and axiom audit. |
| `verification.json`, `axiom-audit.log`, `standalone-replay.log` | First compilation and axiom receipt. The empty standalone log records a run without diagnostics. |
| `independent-verification.json`, `independent-kernel.log` | An independent compile of the exact standalone source plus four declaration audits. |
| `root-replay-receipt.json`, `root-replay.log` | A separate replay and final declaration audit. |
| `portable-replay.json`, `portable-replay.log` | Fresh replay of the distributed scripts and sources in the pinned environment. |
| `source-and-proof-review.md` | Source fidelity, boundary cases and both directions of the proof. |
| `submission/` | Proposed statement, solution, portable replay, and results from both Lean and the unmodified catalogue preflight. |
| `MANIFEST.json` | Explicit publication allowlist. Each payload entry gives its relative path, byte count and SHA-256. The manifest's own SHA-256 is reported separately. |

The pinned environment is Lean `4.33.1` (compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. From this directory, run both commands with a built checkout and Lake on the path.

```bash
bash check.sh /path/to/formal-conjectures
bash submission/replay.sh /path/to/formal-conjectures
```

The first verification receipt also records the hashes of its original build wrapper and two intermediate split files. Those are historical inputs. The portable replay compiles the identical standalone proof and the distinct prospective catalogue pair. Their published digests are in the manifest. The candidate statement contains one intentional declaration placeholder. Its separate solution compiles with warnings treated as errors and only the three standard axioms. On unmodified canonical commit `46e89c03cf25294ccb9a8eb90516ec15dda055e9`, the catalogue checker reported that the proposed ID was unregistered. [Canonical preflight receipt](submission/actual-canonical-preflight.json)

## Existing polynomial result and requested registration

The canonical project's present `mo-259173` declaration quantifies over ordinary polynomials modulo `p^2`. Its documentation expressly identifies this as the special case asked about in a comment. Thomas Ciszek's formalization was merged in [canonical PR 171999](https://github.com/lefttosolve2/open-math-agents/pull/171999), at commit `967780238efb9f85b3d6b0b6cd4cb4ad6fad5091`. The checker reported kernel acceptance and held public credit until `2026-12-04T00:35Z`. That is why an empty solution field on the site did not establish that the polynomial target was free.

The mathematical polynomial result was already proved by Aichinger and Moosbauer: [arXiv:1912.08448, Theorem 11.5, PDF page 23](https://arxiv.org/pdf/1912.08448#page=23). It proves prime divisibility of the number of common zeros over every finite ring of prime-power order under the ordinary degree bound. Its specialization to `Z/p^2Z` rules out a singleton. Their [published article](https://doi.org/10.1016/j.jalgebra.2020.10.033) is credited, as are Brink's restricted-variable theorem and the Barrington-Beigel-Rudich Boolean construction in the manuscript.

The result here concerns all functions and all four desired degree inequalities, including the support bound. It does not replace or refute the accepted polynomial theorem. The requested next step is maintainer-approved registration of the full original question as a distinct linked target, followed by normal checking and independent review of this proof. A reduction under the existing polynomial target would not express that registration. A proposed new filename is not itself a registered or accepted target.
