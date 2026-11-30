# Independent final review: verified factor helpers

Reviewer: `/root/hall_review`. Verdict: **pass for the exact helper bytes below**. This independently prompted reviewer inspected the original and repaired sources and reran the final guarded Lean audits. No proof files were edited by the reviewer.

## Exact artifacts

| Artifact | SHA256 | Independent audit |
| --- | --- | --- |
| `work/HallFactor.lean` | `9cb1030106d4b9dd0e9b080eea64136b5a20aafe977e805f2e79b6676db1f808` | Exit 0 |
| `work/FactorCutArithmetic.lean` | `9f04858a754f7e42d5b8cf11cb566b8cc6734d86a32841b2e86b528f64d81b3a` | Exit 0 |

The audited source hashes are `0539987d37fc9a573b66899efc76d1a3b72cfb73988b0adc4d96de2ff20cfba5` for `verification/HallFactorAudit.lean` and `a9ab8691cfee455853f31ea3278b626386bf2ba3d3353aa44b5129957bb04021` for `verification/FactorCutArithmeticAudit.lean`. Each audit is byte-for-byte the final helper file, followed by one newline and its complete guard file. The comparison is recorded in `review/hall-final-bytecheck.json`.

## Independent execution

I ran:

```text
python verification/run_check.py verification/HallFactorAudit.lean review-hall-audit
python verification/run_check.py verification/FactorCutArithmeticAudit.lean review-arithmetic-audit
```

Both commands exited 0. The wrapper invokes the unmodified shared `runtime_lock.sh` in shared mode around `lake env lean` on already-built imports. The actual command arrays, timestamps, source hashes, and log hashes are preserved in `verification/review-hall-audit.json` and `verification/review-arithmetic-audit.json`.

The runtime reported Lean 4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The Mathlib checkout reports commit `0df444a360eaa60ab8c11dca51a86af692955474`; its tracked worktree was clean at review time. `lean-toolchain` states `leanprover/lean4:v4.33.1`.

Every printed public helper theorem depended only on `propext`, `Classical.choice`, and `Quot.sound`. There was no `sorryAx`. A separate source scan found none of `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe` in either helper. The Hall run retained only unused-section-variable linter warnings; these do not alter the statements or invalidate the proof.

## Statement and definition fidelity

I compared the original and final text of all five theorem signatures through `:= by`: `gadget_hall`, `exists_auxiliary_equiv`, `factor_of_auxiliary`, `exists_factor`, and `cut_arithmetic`. Every signature is textually identical. The shared variable declarations are unchanged. The entire `neighbors` definition is also textually identical.

The guards independently restate the two main helper statements with all their original hypotheses and quantifiers. They invoke `_root_.FleetFactor.exists_factor` and `_root_.HourlyFactorResearch.cut_arithmetic` after the corresponding namespaces have closed. The Hall guard uses explicit `Finset.univ`; this is the same finite edge universe as the original unqualified `univ` under `open Finset`. No target namespace is introduced or shadowed, and neither main statement has been weakened.

The final import lists are narrower than the original umbrella `Mathlib` import. That is an import repair on the same pinned library, not a change to the mathematical definitions or statements. The unchanged originals were attempted first and their failures retained: the umbrella `Mathlib.olean` was not present in the minimal runtime. Those import failures are not evidence that the original proofs compiled.

## Repairs reviewed

The narrowed original Hall draft then exposed three elaboration failures. The final changes extract the right-slot existential witness explicitly and apply `congrArg Prod.fst`; and they use explicit `hxi`/`hyi` equalities when identifying the image of a selected edge, avoiding substitutions that changed dependent local expressions unexpectedly. A first witness-orientation repair also failed and its log was preserved. The final proof follows the same mathematical construction reviewed in `review/hall-review.md`.

The arithmetic mismatch independently identified in the first review was confirmed by the compiler. Both small-cut branches now explicitly commute the middle product. Two `ring` calls were replaced by exact associativity/commutativity identities because the narrower imports did not load that tactic. These changes preserve the original inequalities and case split exactly.

I inspected the original, narrowed-import, failed-repair, and successful-repair logs rather than treating the latest successful output as the entire history. The failed Hall logs printed `sorryAx` while elaboration was incomplete; that is correctly retained as failed-run evidence and does not appear in the final independently rerun audits.

## Mathematical scope

The earlier independent mathematical review remains applicable because the neighbor definition, theorem statements, and construction are unchanged. The Hall argument handles every auxiliary subset. Its private node for each edge index prevents the naive-cloning reuse of a single edge. Extraction gives exactly `k` selected edge indices incident to each vertex on either side, including the zero-degree and empty-side boundary cases.

The arithmetic lemma establishes the Ore-style inequality from its supplied row, column, and large-cut hypotheses. It does not prove those hypotheses for the graph under consideration.

Both artifacts are **helpers**, not the exact catalog target `Erdos743.erdos_743.variants.almost_linear_degree.R2.H1.R1.H2`. A simple-graph application still needs a faithful edge representation; further work must supply graph counting, integrate the arithmetic with the finite factor criterion, decompose the factor into a finite pool of edge-disjoint perfect matchings, and prove the full schedule's guest injectivity and cross-guest pair uniqueness. No regular factor by itself establishes that schedule or the parent tree-packing conjecture.

The official catalog checker was **not run** for these helpers. No submission or upstream acceptance is asserted by this review. The complete machine-readable evidence is in `review/hall-final-review.json`.
