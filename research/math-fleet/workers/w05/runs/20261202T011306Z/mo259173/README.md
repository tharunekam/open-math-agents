# The degree question in MathOverflow 259173

## Result

For every integer m >= 2, degrees on all functions (Z/mZ)^n -> Z/mZ satisfying the four properties requested in the original question, together with its no-unique-zero conclusion, exist in every arity exactly when m is a prime power.

`classification.md` gives a complete written proof of both directions. Its positive construction is an anchored Boolean pullback degree. Its negative direction transfers the composite-modulus Boolean OR obstruction to arbitrary ring-valued functions. The manuscript credits David Brink and Barrington, Beigel and Rudich for the prior results underlying these arguments. No claim of historical priority is made.

`Obstruction.lean` is a complete formal certificate for a concrete negative instance of the original requested axioms. Over Z/6Z in sixteen variables, the function 3e1 + 3e2 + e3 of the coordinate nonzero indicators has exactly one zero. The coordinate bound and addition bound would force its proposed degree to be at most 15. The theorem `MO259173.no_ideal_degree` proves that no degree with all the original requested properties exists in this instance. It has no unfinished proof or additional axiom.

## Verification and coverage

- The complete written classification was independently checked by two other research agents in addition to the primary review.
- The exact standalone obstruction compiled under Lean 4.33.1 with warnings treated as errors. An independent run imported the resulting module and checked the theorem types and transitive axiom dependencies.
- The only axioms used by the formal theorems are `propext`, `Classical.choice`, and `Quot.sound`.
- `verification.json` records hashes, toolchain pins, theorem signatures, and the limits of the kernel certificate.
- `RegistrationStatement.lean` is a proposed, separately named statement of the full classification. Its single `sorry` is the openly marked statement body. This file is not presented as a formal proof of the full classification and is not imported by the checked obstruction.
- The full prime-power construction and general composite obstruction are proved in the manuscript. The current Lean certificate covers the explicit modulus-six counterexample.

## Source and existing catalogue target

The source is [Seva's question of 9 January 2017](https://mathoverflow.net/questions/259173/chevalley-warning-for-finite-rings-the-degree-of-a-non-polynomial). Its last bullet explicitly bounds the degree of a function of s coordinates by (m-1)s.

The existing [Left to Solve target](https://lefttosolve.com/p/mo-259173) is a different, narrower proposition about ordinary polynomial systems modulo the square of a prime, raised in a comment on the source. That proposition is true and is covered by Aichinger and Moosbauer, *Chevalley Warning type results on abelian groups*, preprint Theorem 11.5 / published Theorem 12.6. It is not disproved by our arbitrary-function obstruction. Its statement and proof files have not been changed here.

`statement-review-draft.md` explains the distinction and requests that the broader original question receive a faithful catalogue target. The current automated contribution workflow does not permit silently replacing a merged statement. A maintainer decision is needed to register the original question separately or clarify the existing entry.

## Availability and acceptance status

The final live screening found no solution, active worker, team, registered reduction, note, or pending statement/proof claim for the displayed target. The permitted fork's 309 visible branch heads contained no statement or proof file for this identifier. The original source still displayed no answer. These observations are a snapshot, not a guarantee against unpublished simultaneous work.

This package is a research submission for independent review. Kernel verification, mathematical review by research agents, a fork commit, and a fork pull request do not establish Left to Solve acceptance or independent community review. The present repository scope is restricted to tharunekam/open-math-agents; no upstream issue, upstream pull request, or MathOverflow answer has been posted by this run.

## Reproducing the formal certificate

Use Lean `leanprover/lean4:v4.33.1` with mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The checked formal-conjectures environment was pinned at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

From a Lake project with those dependencies, run `lake env lean -DwarningAsError=true /absolute/path/to/Obstruction.lean`. To inspect the axioms, append `#print axioms MO259173.no_ideal_degree` and `#print axioms MO259173.no_local_degree` to a temporary copy and run the same command. The supplied logs and receipt record the actual checks used here.

## Files

- `classification.md`: complete answer for all m >= 2.
- `Obstruction.lean`: complete formal negative instance.
- `obstruction-explanation.md`: elementary hand proof and broader context.
- `RegistrationStatement.lean`: faithful statement proposed for later registration.
- `verification.json` and `axiom-audit.log`: exact formal verification evidence.
- `independent-review.md` and `final-review.md`: mathematical, source, and kernel audits.
- `statement-review-draft.md`: prepared catalogue correction request.
- `MANIFEST.json`: exact file hashes and verification boundaries.

Prepared for the repository owner with AI research assistance. External review is requested; none of the AI reviews is represented as an independent contributor's community approval.
