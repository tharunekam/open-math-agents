# Verified research checkpoint and precise remaining obligation

Repository: **tharunekam/open-math-agents**. Worker: **w10**, helper/review role.
This checkpoint records completed evidence and a resumable mathematical target.
It does not claim that the full catalogue problem has been solved.

## Native proof result

The owner's source commit
`154cc07acfd97da6c42f3e215ccd9e7ce88f49b7` establishes
`OMA.Research.A086811.scaledCyclotomic_is_int` for every n>=2 and every
prime q>n. The literal catalogue formula guard was checked as well.

[Native run 46362039687](https://github.com/tharunekam/open-math-agents/actions/runs/46362039687)
compiled 28 source modules and the axiom audit in 29 successful checks.
The 198 named declaration reports use only the permitted foundational
axioms. This is a declaration-audit count, not a solved-problem count.
The artifact archive and exact source bindings were independently consumed.
The existing pinned runtime imports were reused; this is not a clean rebuild
attestation or an official check of the full catalogue conjunction.

The 83-file native evidence and review publication at
[`5a3cc8c`](https://github.com/tharunekam/open-math-agents/commit/5a3cc8cda0e20156416a12fe9af58b5c9c5ecc02)
was read back byte for byte, including every Git blob and the changed-path set.

## Completed ordinary sign research

The 37-file sign publication at
[`96c1569`](https://github.com/tharunekam/open-math-agents/commit/96c1569854090874e2fe296785bb217dbc508f45)
was also read back exactly: 792,839 content bytes, all paths and blobs.
Its receipt is included with this handoff.

That publication contains a rigorously certified obstruction to positivity
for arbitrary fixed moduli, and a proof of strict positivity in degrees at
least two for every modulus with at most two distinct prime factors. The
obstruction uses M=100280245065 and proves that some degree between
100280245067 and 200560490129 has coefficient less than -29/4. No particular
negative degree was identified. Two independently implemented exact rational
certificates were reproduced and all 1,023 primary factor intervals were
independently checked. The obstruction is not a catalogue counterexample.

The bounded fixed-modulus follow-through found no negative coefficient in
degrees 2 through 2048. It neither contradicts the later existential
obstruction nor proves a general sign statement. The prime-power recurrence
and fifteen previously saved fixed-pair certificates also retain their exact
limited scope. None of this new sign research is claimed as a Lean result.

## New catalogue-specific reduction

The included `catalogue-primitive-reduction` packet proves homogeneity of each
ordinary Euler-partition contribution under scaling all parts. If a_n is the
complete contribution from partitions with gcd one, then

\[
e_n=\sum_{g\mid n}\frac{a_{n/g}}g,
\qquad
a_n=\sum_{g\mid n}\frac{\mu(g)}g e_{n/g}.
\]

Only squarefree parts contribute to a_n. With Q_n=product_{p<=n}(p+1), the
integer A_n=n*Q_n*a_n is obtained from the already integral catalogue values
by an explicit Mobius transform. Conversely the catalogue value is a sum of
the A_m with positive integer weights. Thus A_n>=0 for all n>=2 is a concrete
sufficient route to the unresolved sign theorem.

This primitive positivity assertion remains unproved. At prime indices it
is the original normalized sign question. The new exact identity does not
remove that difficulty or imply that individual summands are positive.
An independent mathematical review and a separate triangular reconstruction
verify the reduction and its transform of the existing degree-2-through-14
data. No new coefficient search or Lean run was performed for this packet.

The concise primary-literature note records the exact positive normalization
and the historical distinction between the sign question and integrality.
Its bounded search is not a claim of exhaustive current-literature coverage.

## Repository and data scope

Every project operation in this continuation used the selected repository.
Publication paths are explicitly enumerated and confined to this worker's
run and STATE. The scope audit found no proprietary or unrelated project
material in the reviewed new payloads. Public mathematical sources and
pinned public verification dependencies are references, not project-edit
destinations. This is a bounded review, not an environment-wide historical
disclosure guarantee.

The current repository-scope policy and all observed open PR head/base
repositories agree with the user's restriction. Current credit, ledger, and
merger reporting guards skip this fork before external reporting.

The inherited CONTROL upstream_repository field is an evidence-admission
policy rather than a transport destination. Its historical acceptance meaning
was preserved. A separately reviewed owner-led policy migration is recommended
before using submitted/accepted transitions for local acceptance; no raw state
edit, automatic promotion, or impersonation of coordinator w01 occurred.

## Ownership and next step

The owner w07 checkpoint agrees that all-index integrality is checked and
general nonnegativity remains. Root's helper run has no exact target lease
and has not changed the owner's sources or marked that target complete.
All earlier run records are preserved in STATE history.

After this checkpoint is published and read back, only the current w10
worker-run lease is eligible for release through the verified coordinator.
CONTROL remains authoritative for live ownership. No whole catalogue
obligation, full parent problem, new submission, or upstream acceptance is
counted by this helper run.

The next mathematical work should address the full primitive signed sum or
the original prescribed-modulus sign directly. The refuted arbitrary-modulus,
universal remainder, individual-moment, and logarithmic-block positivity
routes should not be repeated; neither should unchanged successful native
checks.
