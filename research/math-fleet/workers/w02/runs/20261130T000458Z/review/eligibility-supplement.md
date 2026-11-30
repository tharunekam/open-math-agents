# w02 second bounded eligibility audit

Completed 2026-11-30 at 00:13:34 UTC. This supplement examines six additional exact targets beyond `eligibility.md`, without leases, claims, new proof development, or remote writes.

## Outcome

No additional target was certified eligible and tractable. Five substantive targets already have proof files on refreshed upstream main. The sixth is a genuine hard unresolved core of Tuza's conjecture, not a finite-Hall/library exercise. Active claim status for that sixth target remains unknown because live brief/board reads failed.

Current source pin: upstream main `b68113ff5edbacb9b6e9a42806de7483831783f2`. Its reductions tree `1de0460c051c523d198339fb378291e23b97bd07` returned 12,718 entries with `truncated=false`. Ownership was checked by full case-sensitive UTF-8 SHA256 integer modulo 10 = 1. No transfers were assumed.

## Six candidates

| Exact target | Mathematical scope | Finding |
|---|---|---|
| `LinearArboricityConjecture.linear_arboricity_conjecture.variants.cubic` | Every finite nonempty cubic simple graph has linear arboricity 2 | Existing proof blob `3ecf67af144fe52bcdb83b11731f7f2c720267ab` |
| `Erdos1010.erdos_1010.variants.rademacher` | Every `n`-vertex graph with `n²/4 + 1` edges has at least `n/2` triangles, with natural-number division | Existing proof blob `ceaf89580d9907b7c43560bc25d6787b4e9a6bc8` |
| `Erdos1033.erdos_1033.variants.fan` | If `n² < 4|E|`, some triangle has degree sum at least `21n/16` | Existing proof blob `7b33897860df2c6a95f84db2510994a3c081207e` |
| `LinearArboricityConjecture.linear_arboricity_conjecture.R1.H1` | Maximum degree at most 2 implies linear arboricity at most `(Δ+2)/2` | Existing proof blob `de9399b24ca4cfc4b70a574ea6710abc859c31a7` |
| `LinearArboricityConjecture.linear_arboricity_conjecture.R1.H2.R1.H3` | For `k≥1`, maximum degree at most `2k` admits a linear forest whose removal reduces maximum degree to at most `2k−1` | Existing proof blob `f9407617ae5668675dcc2b484aa7d75b66c1a214` |
| `TuzaConjecture.tuza_conjecture.R1.H2.R1.H2` | `ν≥3` and no reducible triangle imply `τ≤2ν` | No exact proof file; open core remains; active claims unknown |

Every proof-existence read was pinned to the immutable refreshed main commit, using `proofs/<exact-target>.lean`. Existing main proofs are already decisive exclusions; no shortening exercise was selected.

## Exact remaining Tuza statement

Source: <https://github.com/lefttosolve2/open-math-agents/blob/b68113ff5edbacb9b6e9a42806de7483831783f2/reductions/TuzaConjecture.tuza_conjecture.R1.H2.R1.lean>, blob `a055dbf1c0d11354b46bc95773e4a3e7833711b4`.

```lean
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 3 ≤ trianglePackingNumber G →
    (∀ T : Finset V, G.IsNClique 3 T → ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet,
      ∃ t : Finset V, G.IsNClique 3 t ∧ 2 ≤ ((t : Set V) ∩ (T : Set V)).ncard ∧
        ¬ (∀ x ∈ e, x ∈ t) ∧ ¬ (∀ x ∈ f, x ∈ t)) →
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G
```

`trianglePackingNumber` is the maximum number of pairwise edge-disjoint triangles; `triangleCoverNumber` is the minimum number of edges meeting every triangle. The irreducibility premise says that for every triangle and every pair of graph edges, some triangle sharing an edge with it avoids both chosen edges. The checked source explicitly identifies this as the hard dense case, and no proof was attempted.

### Reduction closure and pending work

The sole merged descendant reduction is [TuzaConjecture.tuza_conjecture.R1.H2.R1.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/b68113ff5edbacb9b6e9a42806de7483831783f2/reductions/TuzaConjecture.tuza_conjecture.R1.H2.R1.H2.R1.lean), blob `23e7b2b043129989aed5c46d113daf9e9ecf7891`. It separates:

1. Packing number exactly 3 always has a reducible triangle. Its proof exists, blob `961ca332403ee087e0604450f3594823e64d7b86`.
2. Packing number at least 4 with no reducible triangle. Its exact proof file is absent at the pin, and there is no further merged descendant reduction in the complete reductions tree.

Thus this retrieved reduction does not establish parent closure. The original parent and its `R1.H2` proof files were also absent. This is a source-tree observation, not certification of live service status.

A complete live exact-ID title query returned `total_count=1, incomplete_results=false`. The sole result was [PR #95838](https://github.com/lefttosolve2/open-math-agents/pull/95838), OPEN and unmerged at `37fa4657f0324c1a8deb1ecdba5aba922f41a5f8`, author `UrielSC26`, base `main`. Its sole changed file is `reductions/TuzaConjecture.tuza_conjecture.R1.H2.R1.H2.R1.H2.R1.lean`: a descendant reduction, not a competing exact proof. Its proposed four-way split still leaves hard cases open. No matching exact proof PR or AGY match was returned by this query; unusual titles or subsequently arriving work remain a prepublication recheck requirement.

The exact agent brief and `/api/desk/board?problem=<exact-id>` were inaccessible through the web tool. No claim endpoint was called. Active claims remain unknown, so the target was not declared eligible.

## Next action

Continue verification and independent review of the saved capacity-one Hall factor work. Do not replace the occupied seed with this hard Tuza core merely because its proof file is absent. A future target selection needs a substantive tractable exact statement plus complete current solved/closure, pending exact-file PR, and active-claim evidence.
