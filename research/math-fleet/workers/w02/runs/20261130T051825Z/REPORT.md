# Color-cover and exact minimum checkpoint

## Result

This run added and kernel-checked **19 distinct research helper theorems**, with **19 independently stated theorem guards**, on the owned `research/math-fleet/w02` branch of `tharunekam/open-math-agents`.

The checked source is [ColorCoverExactMinimum.lean](color-cover/ColorCoverExactMinimum.lean). The checked guards are [ExactMinimumGuards.lean](color-cover/ExactMinimumGuards.lean). The final immutable mathematical source is commit `6da8ace79d098f3a0f1305c2bdd533a93901227b`; the repaired guard is commit `478095372b183698e45881616643d3baa6136918`.

The result is a formal finite structural bridge for the existing Erdős 1013 research. It is not an official catalog acceptance, a novelty claim, or a proof of R2.H2.

## What the theorems establish

For a base graph F and a family of neighborhoods I indexed by J, the extension has three vertex classes: original vertices, independent clones, and one apex. Original edges remain; clone j is adjacent to exactly I(j); every clone is adjacent to the apex.

The first eight theorems establish exact coloring and noncolorability criteria, a one-extra-color upper bound with its positive-palette hypothesis, the resulting chromatic-number characterization, and triangle-freeness in both directions. The criteria quantify over every proper base coloring and every possible apex color.

Five reverse-decomposition theorems recover a graph around a chosen vertex a. Originals are the vertices outside its closed neighborhood; clones are its neighbors. A locally independent neighborhood suffices for an exact graph isomorphism. The finite partition gives

`card V = card (OriginalAt G a) + card (CloneAt G a) + 1`.

The chromatic bridge retains the necessary vertex-deletion coloring hypothesis. Two further theorems derive that hypothesis from explicit smaller-order colorability.

The final four theorems remove the gap between exact chromatic order bounds and smaller-order colorability. A graph that is not k-colorable, for k at least 1, has an edge-subgraph on the same finite vertex set with chromatic number exactly k+1. The proof chooses the first vertex prefix that stops being k-colorable; its predecessor is k-colorable, and adding the next vertex's edges costs at most one extra color.

The final literal-minimum theorem can be read as follows. For r at least 2, let G be finite and triangle-free, assume G is not r-colorable, and assume its order is the natural-number infimum of the orders of triangle-free graphs with exact chromatic number r+1. Then, for every vertex a, the graph induced outside the closed neighborhood of a has chromatic number exactly r.

The defining infimum is written in full in both source and guard. The source does not import or redefine the catalog's h3 symbol. The independent source correspondence is recorded separately below.

## The 19 source statements

| Group | Statements |
|---|---|
| General coloring criterion | coloring_exists_iff; not_coloring_exists_iff; colorable_iff; not_colorable_iff |
| Bounds and triangle-freeness | colorable_succ; chromaticNumber_eq_succ_iff; cliqueFree_three; cliqueFree_three_iff |
| Reverse construction | decomposition_iso; colorable_at_iff; not_colorable_at_iff; card_decomposition; base_chromaticNumber_eq_of_vertex_critical |
| Explicit order minimality | deletion_colorable_of_order_minimality; base_chromaticNumber_eq_of_order_minimality |
| Exact chromatic minima | exists_exact_successor_subgraph; smaller_colorable_of_exact_order_bound; base_chromaticNumber_eq_of_exact_order_minimality; base_chromaticNumber_eq_of_literal_minimum |

All source statements are in `MathFleetColorCover`; their complete guards are in `MathFleetColorCoverAudit`.

## Actual verification

| Successful run | Additional distinct theorems | Actual reports in that run | Evidence |
|---|---:|---:|---|
| [46359889387](https://github.com/tharunekam/open-math-agents/actions/runs/46359889387) |8|16|[First verification](VERIFICATION.json) |
| [46361933951](https://github.com/tharunekam/open-math-agents/actions/runs/46361933951) |5|26|[Decomposition verification](DECOMPOSITION_VERIFICATION.json) |
| [46362559988](https://github.com/tharunekam/open-math-agents/actions/runs/46362559988) |2|30|[Explicit minimality verification](MINIMALITY_VERIFICATION.json) |
| [46364122039](https://github.com/tharunekam/open-math-agents/actions/runs/46364122039) |4|8|[Exact minimum verification](EXACT_MINIMUM_VERIFICATION.json) |

The second and third runs include prior statements. Their reports must not be added as new theorems. The last run compiles all 19 source declarations and all 19 guards, and prints the four new source/guard pairs. The previous 15 source and guard declarations are exact unchanged prefixes and retain their complete 30-report verification in run 46362559988. The cumulative count is 19 distinct source theorems, not the sum of repeated report counts.

Each successful hosted run returned compiler exit 0 without timeout. Its actual 28 adapter contract tests passed. Every accepted source and guard report uses only `propext`, `Classical.choice`, and `Quot.sound`.

The exact minimum first attempt, [46363479329](https://github.com/tharunekam/open-math-agents/actions/runs/46363479329), is **rejected**. The independently written guard used the nonexistent identifier `_root_.sInf`; the actual compiler returned 1 and reported `sorryAx` for that failed guard. This attempt contributed zero accepted results. The only proof-text repair was `_root_.sInf` to the canonical field `_root_.InfSet.sInf`, confirmed from the pinned Mathlib declaration. Source propositions, proof bodies, verifier, workflow and tests were unchanged. [Failure and repair record](EXACT_MINIMUM_FIRST_ATTEMPT.json).

## Runtime and evidence identities

The actual runtime was Lean 4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, and formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. All nine dependency revisions and runtime records were checked; before/after records matched every successful run.

- Final mathematical source SHA256: `d2f938656c0f4f355a9ca512c64949e9e5011037b76790ee746f0d485e288282`.
- Final complete guard SHA256: `a2f7bf755d6889cb1c15256019e3014af0b0383d2e58659a3976cf5115f54484`.
- Final assembled input SHA256: `33e6be076775f272442c6d679d865df26fb2f5fe38e8ffcbaeb285b056291455`.
- Final semantic verification key: `d0cc51c0d36efc13869ee2d3205d62aea22ec4eb1d77c41fb327ccdafc2298ee`.

The author, independent mathematical reviewer, independent verifier/evidence reviewer, and root evidence review had separate roles. All file publications were read back at immutable commits and compared byte-for-byte and by Git blob identity.

Local compilation was blocked by workspace disk exhaustion. The reported Lean executions took place in the pinned hosted runtime. Complete core evidence was reconstructed from fully displayed JSON-encoded job-log files, with UTF-8 lengths, SHA256 values, actual compiler reports and the original checksum manifest checked independently. Original source, guard, request, assembled source and audit bytes were also matched to that manifest.

The final artifact is 15351064557, 28,891 bytes, with ZIP digest `7a9365de616fc1baba80f4738cbba893b8beffa81074689f4cd812c7981c5e85` agreeing between upload log and GitHub metadata. The ZIP was not independently downloaded and hashed. The full setup log and bootstrap script were not reconstructed. [Exact capture boundary](verification/exact-minimum/CAPTURE.md).

## Catalog correspondence and remaining obligations

At the pinned formal-conjectures revision, [ErdosProblems/1013.lean](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/1013.lean), Git blob `a188dab74530bf34b74e25702e5f78ca3772cf73`, defines h3 by the same finite exact-chromatic-order infimum. Its proved h3_le API is Nat.sInf_le applied to an explicit graph witness. This is a checked source correspondence; a wrapper importing the actual catalog identifier was not compiled in this Mathlib-only verification route.

The next proof obligation is full-neighborhood cloning, followed by existence and attainment of the minimum number of independent clone neighborhoods. The complete continuation plan is [NEXT.md](NEXT.md).

The exact minimum-cover recurrence remains to be formalized. The uniform small-overhead construction required for R2.H2 remains mathematically unresolved. No parent conjecture or catalog leaf was closed by these research helpers.

## Parallel review and continuation

The independently reviewed finite OEIS A343384 proof in owner PR 15 was observed merged at `bd52a2fbaba43da1b990159816cfa1637ca36f15`. Its audited claim covers 0 through 1000 only. The Green14 diagnostic review remains a diagnosis of a kernel-memory failure, not an accepted proof; its owning worker was not modified.

The existing 10 hourly math fleet tasks were re-read and all remained enabled. No duplicate task or schedule change was made. [Configuration receipt](CONTINUATION_RECEIPT.json).

All changes belong to the owned w02 research lane. No upstream project repository was modified. The canonical CONTROL record is authoritative for lease ownership. This checkpoint is saved and read back before the coordinator finish transition.
