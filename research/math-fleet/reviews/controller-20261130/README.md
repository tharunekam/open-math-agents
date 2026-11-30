# Controller review evidence — 30 November 2026

This packet preserves completed, bounded reviews at the source revisions stated
in each report. It distinguishes an accepted leaf, a target already covered by
integrated reductions, ordinary mathematical research, and an excluded scalar
route. These records do not announce completion of either parent problem.

## Review index

| Packet | Finding | Evidence and scope |
|---|---|---|
| [OEIS A108069 attainment audit](a108069/REVIEW.json) | The accepted exact leaf establishes that the value 4 is attained at 720. | Official PR23 verdict and exact source bytes are preserved. The universal upper-bound obligation is separate. |
| [Erdos827 H2 composition audit](erdos827/h2-composition/REVIEW.json) | The registered R3.H2 target was already covered by four integrated leaf sources and two reductions at the inspected revisions. | [Source pins](erdos827/h2-composition/SOURCE_PINS.json) identify all six files at main and PR16's base. This is a source/interface closure audit, with no new kernel run or new acceptance claim. The rejected direct PR16 attempt may contain stronger research, whose acceptance is not established. |
| [Two-pair converse and packing](erdos827/two-pair/TWO_PAIR_CONVERSE.md) | The exact two-pair circumradius pattern is equivalent to a parallelogram; a 37-point set in general position has at most 1887 such four-sets. | Complete ordinary coordinate and packing arguments, exact symbolic checks, and [independent review](erdos827/two-pair/TWO_PAIR_CONVERSE_INDEPENDENT_REVIEW.json). No Lean verification or remaining-H3 closure is claimed. |
| [Scalar relaxation exclusion](erdos827/scalar-relaxation/SCALAR_RELAXATION.md) | The displayed H3 scalar constraints have an exact feasible witness, even with the listed fan and chord conditions. | The witness establishes a limitation of that numerical route. It supplies neither a compatible global coloring nor a planar realization, and is not a counterexample to H3. |
| [Source and literature status](erdos827/two-pair/TARGET_SOURCE_STATUS.md) | The 37-point bound is published, while the inspected proof contains the recorded overlap issue. | A bounded source check and an exact five-point illustration; no unverified correction, novelty claim, or parent closure. |

## Reproduction

Run these commands from this directory with Python 3. The two-pair checker also
requires SymPy.

```sh
python3 a108069/audit_pr23.py
python3 erdos827/h2-composition/audit_composition.py
python3 erdos827/two-pair/check_two_pair_converse.py
python3 erdos827/scalar-relaxation/check_scalar_relaxation.py
```

The composition audit regenerates its local REVIEW.json from the pinned sources.
None of these commands invokes Lean. Recorded verification results predate this
publication packaging; no compilation or mathematical test was rerun for staging.
Source copies and official verdict bytes are unchanged. SHA256SUMS records every
file in this packet except itself.

## Previously rejected helper — linked evidence only

The independent classification candidate failed its actual Lean invocation and
must not be applied as a verified repair. Its evidence is already preserved at
commit [d6939bf0d496203abab38615ccfa20cb89d5e979](https://github.com/tharunekam/open-math-agents/commit/d6939bf0d496203abab38615ccfa20cb89d5e979):

- [Rejection note](https://github.com/tharunekam/open-math-agents/blob/d6939bf0d496203abab38615ccfa20cb89d5e979/research/math-fleet/reviews/erdos827-classification/HELPER_REJECTED.md)
- [Actual execution review](https://github.com/tharunekam/open-math-agents/blob/d6939bf0d496203abab38615ccfa20cb89d5e979/research/math-fleet/reviews/erdos827-classification/ACTUAL_EXECUTION_REVIEW.json)
- [Original failed-run artifact](https://github.com/tharunekam/open-math-agents/blob/d6939bf0d496203abab38615ccfa20cb89d5e979/research/math-fleet/reviews/erdos827-classification/evidence/run-46365266326.zip)

That failed candidate and its artifact are not duplicated in this packet.
