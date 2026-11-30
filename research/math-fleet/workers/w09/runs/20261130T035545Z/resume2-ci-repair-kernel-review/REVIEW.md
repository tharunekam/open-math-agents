# Independent review of the kernel-lift CI repair

**Verdict:** pass for the minimal repair's source/API review. No correction is
requested. The repaired helper is not yet compiled or kernel checked.

Reviewer: `/root/counting_formalization`. Repair author: `/root`. This is an
independent review of the root-authored six-site repair. The reviewer authored
the original helper, so this report does not claim to be a new independent
review of all original mathematics; the earlier independent review remains
separate.

## Exact inputs and scope

The reviewed repaired source is
`resume2-ci-repair-kernel/KernelLiftCounting.lean`, SHA256
`970e64b20a3b86c67eb310a60d90d597dfa2758ebd998eb5ded446ba90902133`.
Its unchanged guard has SHA256
`1f8fb553a0932223530d7adda314214e39944282609b8aec7b210651a2897ee5`.
The actual failed source has SHA256
`9e98d91b0311de3e3573fc33d8e0f74109069c2f9321257e79bfa64e14148974`.

I read the complete actual compiler log from run `46372248995`, the full
repaired source and guard, the complete diff, the repair metadata, and the
repair generator. I independently checked exact bytes and type headers with
`verify_sources.py`. The original source and the previously frozen requests
remain unchanged. No source or request was edited during this review.

## Diagnostic-to-repair correspondence

The actual invocation returned exit code `1` without timing out. There are ten
error messages: six originating API/elaboration errors and four later
`No goals to be solved` messages immediately following failed closure tactics.

| Originating site | Reported problem | Reviewed replacement |
| --- | --- | --- |
| Reconstruction, left summand | `le_sup_left` was not elaborated as a membership implication | `Subgroup.mem_sup_left hker` |
| Reconstruction, right summand | `le_sup_right` was not elaborated as a membership implication | `Subgroup.mem_sup_right hl` |
| Tuple closure lies in `K` | `Subgroup.closure_le.mpr` was not a valid constant application | `(Subgroup.closure_le _).mpr` |
| Projected closure lies in the image subgroup | Same explicit-argument issue | `(Subgroup.closure_le _).mpr` |
| Padding, forward inclusion | Same explicit-argument issue | `(Subgroup.closure_le _).mpr` |
| Padding, reverse inclusion | Same explicit-argument issue | `(Subgroup.closure_le _).mpr` |

These replacements exhaust the diff. Every theorem statement, surrounding
variable/instance declaration, definition, remaining proof expression, and
comment is preserved exactly.

## Proof and API assessment

In reconstruction, `hker` places `g * l⁻¹` in the left subgroup and `hl` places
`l` in the right subgroup. The subgroup-specific membership inclusions put
both elements in their supremum. The existing multiplication and cancellation
then recover `g`; the noncommutative multiplication order is unchanged.

At each of the four closure sites, the goal is an inclusion from a subgroup
closure into a definite target subgroup. Supplying that target argument to
`Subgroup.closure_le` produces the required equivalence. Its reverse implication
reduces the goal to the same range-membership argument already present. The
underscore is inferred from the target subgroup in the goal; no hypothesis or
conclusion has been weakened.

I independently consulted the current official
[subgroup lattice API documentation](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Group/Subgroup/Lattice.html).
It confirms that `mem_sup_left` and `mem_sup_right` accept membership in the
respective summand and return membership in the supremum, and that
`closure_le` takes its target subgroup explicitly. The documentation is
current, not an independent validation against the pinned CI installation.
The coordinator separately reported checking the explicit target-subgroup API
in the pinned dependency. Actual compilation remains the required final gate.

## Independent mechanical checks

The portable `verify_sources.py` derives paths from its own location and makes
no Lean or network invocation. Its output, `BYTE_AND_POLICY_CHECK.json`, records:

- Exact source and guard hashes and equality of the guard to the failed run's
  actual artifact.
- Exact reconstruction of the repaired bytes by the four closure replacements
  and two subgroup-membership replacements only.
- All 12 public theorem headers unchanged, and all 12 guard headers matching
  after namespace qualification and whitespace normalization.
- Equality of the supplied diff to the independently generated full diff.
- Passing source/guard lexical policy checks and byte limits using an unchanged
  reviewed adapter snapshot's pure functions.
- The six originating and four cascading diagnostics, actual nonzero exit code,
  and unchanged original source and frozen requests.

The snapshot used for this local policy check is explicitly identified in the
JSON report. It is not asserted to be the actual w09 CI adapter's complete byte
identity. No checker, policy, source statement, guard type, timeout, or limit was
altered.

## Remaining verification

The repair is suitable for the coordinator's bounded rerun with the unchanged
12-pair guard. Successful elaboration and permitted transitive axioms for all
12 source/guard pairs must still be observed. The earlier failed run and its
downstream `sorryAx` prints are not a success result for this repaired source.
