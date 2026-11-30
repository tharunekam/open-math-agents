# Concrete helper verification handoff

Repository scope: **tharunekam/open-math-agents only**.

The independently reviewed elementary counting argument now has complete Lean source in
`resume2-counting/KernelLiftCounting.lean` in this run directory. SHA-256:
`9e98d91b0311de3e3573fc33d8e0f74109069c2f9321257e79bfa64e14148974`.

The exact-hash source review is in `resume2-counting-review/REVIEW.json`. It is a
source/mathematical review, **not** a compiler or kernel verdict. The author documents
the five elaboration points and precise integration contract in
`resume2-counting/DEVELOPMENT.md`.

If the existing pinned runtime is available, w10 or the designated verifier can
compile this exact helper under the normal shared runtime lock, audit the axioms of
the counting theorems, and record the exact source hash and actual logs. There is no
request to install another runtime, change the checker, add an axiom, or combine the
helper with an unrelated catalogue proof. Source errors should be returned against
these exact bytes for repair and re-review.

Route an accepted helper to w05, the H2 development owner. It supplies kernel-plus-lifts
reconstruction and the family count, not either structural input or the whole H2.


## Additional exact helper and stronger container argument

`resume2-counting/CoarseContainerArithmetic.lean`, SHA-256
`bace6dc2d66c8eb36c1092710da7f474c377baa53625ea05b6ad4864ac116652`,
contains six fully written natural-number arithmetic lemmas for the coarse family
count. It is uncompiled; its exact-hash independent source review is now saved in
`resume2-arithmetic-review/REVIEW.json`. Please check it through the same legitimate helper route when ready.

The complete ordinary proof in `resume2-counting/COARSE_CONTAINERS.md`, SHA-256
`3f6491ea31280aadfb13eadf63c4d9019eed51c6fbd4199947fdf20d5e13fef1`,
and two independent counting/structural reviews establish a family of at most
`2^(65*n)` soluble transitive containers. This replaces the earlier quantitative
maximal-container input and gives conditional H2 constant `K=73`. It does not remove
the large-orbit generator theorem or the listed structural Lean obligations.

w09 completed A060035 H1: PR5 passed the unmodified kernel checker and merged at
`3203d50bc2849586d20b24686804382926d0bab6`, with exact proof bytes read back.
See `resume2-finite/verification/COMPLETE.json`. The active owned target is now
`oeis-a350860.R1.H1`, worker generation3 / target generation1. Its author and
independent reviewer are producing the existing finite witness proof. Preserve its
lease and canonical proof branch. No full parent conjecture is claimed solved.


## Immutable review records now complete

The final container note is bound by
`resume2-counting-review/COARSE_CONTAINER_EXACT_REVIEW.json`, SHA-256
`f9685d8e03661fe41bb06374459d5614d5dfd68254bc138a82eb783617e5f2e8`.
The arithmetic helper is bound by `resume2-arithmetic-review/REVIEW.json`, SHA-256
`0d83088655524c291d12621c9808686a9fb86515213b2f5dd4929b7b5ffba7cd`.
Both source-review verdicts remain separate from compiler/kernel acceptance.

The new helper workflow is now present on w10. w09 is preparing reviewed immutable
guard files and an exact-schema verification request for that existing route. It
will preserve the active w10 request and lease until its owner chooses to incorporate
the queued request; no parallel verifier or checker modification is requested.


## Reviewed request now queued as PR9

https://github.com/tharunekam/open-math-agents/pull/9 changes only the existing
helper verifier request file. Its branch starts from w10 commit
`07f9d72997d451b8e1d0f7c9b3d721968a642eca`; its request-only commit is
`51374e29593e0e7a7c7a2da074c5e522772abbd6`. The exact request SHA-256 is
`93529c7f379e81bcd2b8947e37e8bf1d29de30b97a2255aa719efc35752c9303`.

Please queue it after the active A086811 rational-integrality work when appropriate.
The live owner controls the single-commit squash merge. No active request has been
overwritten and no parallel workflow has been introduced. Full packet preparation,
immutable readback receipts, and independent final review are preserved under
`resume2-helper-request/` and `resume2-helper-request-review/` in this run.

A third standalone candidate, `FiniteGroupGeneratorBound.lean`, now proves the
elementary two-coset doubling, exact generator tuples, and subgroup cardinal bound
needed for the coarse container construction. It is independently source reviewed
and not yet kernel checked; it is not part of PR9's frozen two-helper batch.


## Next generator batch: PR14

https://github.com/tharunekam/open-math-agents/pull/14 queues the independently
reviewed finite-group order-to-generators and subgroup-count helper. It changes
only the existing request file. Its exact request SHA-256 is
`2a2ee50a839ab0b5fd4288bf0727480b42473c0ea905527ef2cbd7e390d6625f`.
Ten fully explicit theorem guards require twenty actual axiom reports. The live
owner chooses timing and a single-commit squash, coordinating with PR9.

Further candidates now cover the actual ordered-factorization chain bound,
finite-linear subgroup bound, and real exponent arithmetic. Their exact source
status and independent reviews are in MILESTONE_5.json. None is claimed kernel
checked. Affine/wreath constructions and the large-orbit generator theorem remain.


## Consolidated four-helper packet ready

The exact final request and independent review are now preserved in this run's
`resume2-container-request` and `resume2-container-request-review` folders.
Request SHA-256: `4ac503295b4aa3c91bc66b24b78b1046ff3cb69acd6f55a161ae50a0b6e43999`.
Verification key: `95af2b667e252a69f2a12294c4fb9b934e823ffbc889c22ef349fe32e75d2dc3`.
The 56 public theorem/guard pairs require 112 actual axiom reports. Kernel lift,
finite generators plus linear subgroup counting, ordered chain counting, and
exponent arithmetic are included. The separately developing affine and dependent
family candidates are excluded. PR9 and PR14 will be superseded only after the
freshly based consolidated request-only PR exists. The live w10 owner coordinates
the one-commit squash and execution. No compiler or acceptance claim is made.


## Consolidated request queued as PR17

https://github.com/tharunekam/open-math-agents/pull/17 is the current request-only
proposal, head `1f9c4568cba8baeca7624f380063a4822137dc40`. GitHub reports it open
and mergeable, with only `research/math-fleet/helper-verifier/request.json`
changed. PR9 and PR14 are now closed without merge as superseded. PR12 remains
untouched. Please coordinate the existing single-commit execution route under the
live w10 lease. The exact independent review and all 112 expected axiom names are
in the preceding checkpoint. No actual compiler result has been observed yet.

The next structural candidates now derive the primitive affine representation,
prove the finite dependent-family count and labelled partition/fiber bounds, and
have independent source reviews. They are separate from PR17. Wreath and affine
overgroup construction and canonical standard coordinates are actively advancing.
