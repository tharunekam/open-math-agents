# Second owner-run failure: missing polynomial notation scope

Reviewer: `/root/integrality_review`. Repository: `tharunekam/open-math-agents` only.

## Actual evidence and changed status

I independently fetched the job listing and decoded job logs for [run 46361403146](https://github.com/tharunekam/open-math-agents/actions/runs/46361403146), job `141657147383`, at commit `f38b0607bfc5c0a95542b3a2054762cd7514f667`. The job completed with failure at `2026-11-30T05:45:28Z`.

The exposed verification result records 24 successfully compiled modules. `NormalizedCyclotomicUnits` now has exit code zero. The owner's current source already fixes the prior reversed nonzero condition, normalized-one conditional, and inner polynomial-product coercion. **The earlier three-hunk patch should not be reapplied.**

The next module, `SeriesEulerFactor`, has exit code one. Compilation stops there, before the later coefficient bridge and all-index endpoint modules. The complete declaration axiom audit was not reached (`axioms` is empty). This is not a complete native acceptance result.

The exact failed manifest SHA256 is `73b6bb7321c58a7ec159b0e3e076d4b513a070bded928f4608ad534b584e0179`. The failed factor source has SHA256 `3ec84e84bbf4136dbcd6d16bcc5ed8092fcaaed46af3d4882de47dcd6f7fd919`, git blob `6fff1a62ad59999403130aa9e2947115d0154366`. Its computed hashes agree with both the connector's source metadata and the actual verification result.

## Concrete new blocker

At source lines 51, 71, and 78, Lean reports `failed to prove index is valid` while elaborating `ℤ[X]`. The diagnostic context contains an unintended implicit `X` and an indexing obligation such as `⊢ ?m.13 ℤ X`. The source opens only `BigOperators`; it does not open the polynomial notation scope.

The exact pinned Mathlib source declares:

```lean
@[inherit_doc] scoped[Polynomial] notation:9000 R "[X]" => Polynomial R
```

Thus `ℤ[X]` needs the `Polynomial` scope here. Without it, the bracket expression is parsed as indexing rather than the polynomial type. The later unknown identifiers `finiteEulerFactor_geometric_prefix` and `finiteEulerFactor_one_exponent` are consequences of the earlier failed declarations; they do not establish a separate mathematical gap.

Primary declaration: [Mathlib Polynomial/Basic.lean at 0df444a](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Polynomial/Basic.lean), git blob `60c0b97c08c1ba14cdfabdc1677733fbfa380f66`.

## Minimal suggested change

Replace the existing line

```lean
open scoped BigOperators
```

with

```lean
open scoped BigOperators Polynomial
```

This activates the intended notation without introducing unqualified polynomial names, modifying a proof body, adding a premise, or changing a runtime option. The exact one-word patch is in `SERIES_EULER_SCOPE_SUGGESTED.patch`; the complete proposed file is `SeriesEulerFactor.suggested.lean`, SHA256 `55806aa881231101ceda610f0d2a8bf607dc96f139d088b22080051fefb8bdd8`.

The live owner ref was checked again before saving the suggestion and still pointed to `f38b0607bfc5c0a95542b3a2054762cd7514f667`; no already-published repair of this new blocker was observed. This suggestion has not been applied to the owner branch or compiled. A fresh native run is required and may reveal later proof errors after these signatures elaborate.

## Preserved local evidence and limits

`SeriesEulerFactor.actual.log` contains the exposed factor-module diagnostics with GitHub timestamp prefixes removed. `verification.actual.json` is the parsed and reserialized verification result exposed by the same job. The original factor source and the owner's repaired normalized-unit source are preserved separately. `DIAGNOSIS.json` records the run, job, commit, module results, and exact file hashes.

No owner file, owner branch, frozen fifth-batch source, or runtime was changed. This diagnosis makes no whole-target, nonnegativity, or kernel-success claim.
