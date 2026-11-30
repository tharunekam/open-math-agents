# Green14 gap 112, red 74 and red 83: independent exact-source review

The exact leaf `Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1` passes independent mathematical and source review. Two different finite calculations support the same literal statement. The normal hosted checker has now accepted this exact source, and proof PR 38 has merged into main with unchanged proof bytes. The preserved receipt binds these separate gates.

## Exact conclusion and source

Positions are zero based. Assume the coloring on positions 0 through 216 is red at 74, 83, 108 and 112, blue at 109, 110 and 111, and avoids red three-term and blue fifteen-term arithmetic progressions of positive common difference. The conclusion is that some integer `1 <= d <= 108` has both `217 - 2*d` and `217 - d` red. The colors at 74 and 83 are assumptions, not inferred conclusions.

Color 217 red. The independent finite obstruction rules out an extension still avoiding both forbidden progressions. A blue progression cannot use the new red endpoint, while a red progression lying entirely in the original prefix would contradict prefix avoidance. The new red triple therefore ends at 217, and its first two terms supply exactly the required witness. Its natural subtractions and `Fin` projections do not wrap or truncate.

The reviewed [PR 38](https://github.com/tharunekam/open-math-agents/pull/38) head is `f9f2ab872609a019488b01ba0354882f820b08af`. The exact proof SHA-256 is `07e67395986fac248f2f0a615e10032744e4b123068799de1993ff3e71d15f33`; its Git blob is `4307fad8fbffdda72f12c125b6801e0b8f90bac4`. The registered reduction blob is `e7eca2d401cd73182a19a5b41e8d4c3421c7c513`. Both snapshots here were checked against those identities.

The source's opening comment labels the gap `(108,120)`, whereas the formal statement, masks, and proof terms use `(108,112)`. The review records this comment discrepancy. No mathematical repair to the frozen source is requested.

## Independent verification

The first implementation independently reconstructs the bit masks and lookup tables and replays every exact source certificate. All 168 finite calls return true, as do all 167 enclosing binary splits and five forced-red steps. It also checks the literal endpoint type, every relevant decode entry, the progression encodings, and red-triple exclusion geometry.

The second implementation constructs an ordinary Boolean clause problem directly from the progression definitions. Its separately written Python verifier checks every inference in a proof-producing search: 11,772 red-triple clauses, 1,590 blue-progression clauses, eight fixed colors, 2,068,345 unit inferences, 50,430 complete binary splits, and 50,431 contradiction leaves. This calculation is independent of the Lean bit masks and lookup hints.

The raw clause trace has SHA-256 `b23cc9421421bf0923f1b6b76d2f0adeae49e93f10be0078cb26ec723694dcfd`. Its compressed copy is an optional generated artifact and is not committed in this packet; the complete deterministic generator, separate checker, and verified result are included. This qualifies the optional compressed-trace reference in `independent_coloring_review.md`.

Run the source replay from this directory:

```sh
python replay_certificates.py
```

To regenerate and independently check the clause certificate:

```sh
g++ -std=c++17 -O2 independent_coloring_dpll.cpp -o independent_coloring_dpll
./independent_coloring_dpll
python check_coloring_trace.py independent_coloring.trace
```

These reproduce ordinary exact computations, not a new Lean invocation. The completed native gate is [normal run 46374304483](https://github.com/tharunekam/open-math-agents/actions/runs/46374304483), job `141698102353`. The downloaded original artifact has SHA-256 `2a6a259baca0cd6b9fd253e991dc108694b631bdde8a2bc3dbeab4a8857fa971`, matching GitHub's digest. Its actual verdict accepts the exact registered H1 and reports only `propext`, `Classical.choice`, and `Quot.sound`. The archived log contains benign proposition-as-definition warnings and one actual solution axiom report. Source, checker, lint, workflow, actual CI merge, and final main merge bindings are recorded in `HOSTED_RECEIPT.json`; run `python audit_hosted.py` to replay the local receipt checks. The normal artifact contains the verdict and PR number, not a full runtime compilation unit; the expected guard is reconstructed from the unchanged checker.

## Scope and adoption

This is an additive review proposal into the live w04 owner's research branch. It changes no worker state, leases, CONTROL, submitted proof, checker, or workflow. The snapshot files are evidence under the review directory. This exact child does not by itself close its three sibling color cases, the modular parent, or the full van der Waerden problem. The live owner completed proof publication at main merge `7ebd31f312e008e4ab3c633acc6b36d22688cd82`; an independent fetch of the merged file confirms the same proof blob. This packet preserves the independent source and receipt reviews of that completed exact leaf.
