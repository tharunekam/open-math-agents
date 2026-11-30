# w02 continuation: six new exact candidates

Audit completed 2026-11-30 at 00:29:11 UTC. This is a disjoint queue beyond the 16 prior exclusions, selected for finite combinatorics, elementary source mathematics, or a likely short established-library route. No target was claimed, no new proof was developed, no compiler verdict was asserted, and no remote state was written by this reviewer.

## Conclusion

All six new candidates are excluded from competing development. Five already have exact proof files on live upstream main. The sixth, Erdős 697's elementary density bound, has two open exact-file proof PRs and an inherited source-definition issue. There is no newly certified eligible target in this bounded batch.

Source pin: upstream `main` **`d241ce874b04b4853f3e9c95cdf26c02f9eef309`**. The previously downloaded catalog was used only as an index. Every exact proof existence query and source-definition read used live GitHub state or its immutable source pin.

## Candidate queue and decisions

| Exact ID | Mathematical statement and why considered | Live disposition |
|---|---|---|
| `Erdos954.erdos_954.variants.lower` | For every natural `x`, Rosen's sequence has at least `x` representations `a_i+a_j≤x` with `i≤j`, `j≥1`. A genuine inductive counting statement. | Already proved: blob `032dff582f473a8a263c3a7b4e1eaa0c9b366efc`. |
| `Erdos1088.f_isLeast` | For every dimension `d` and size `n`, the defining infimum for the distinct-distance subset threshold is attained. Requires proving the admissible-cardinality set nonempty. | Already proved: blob `a1b8067a30a0e9d887e11e70e1984fa7c030ff2a`. |
| `OpenQuantumProblem23.hesseFamily_pairwise` | Every two different vectors in the explicit nine-vector Hesse qutrit family have squared overlap `1/4`. A finite complex-algebra calculation. | Already proved: blob `4c82f8ddd9139efd428b6b7f0610b83463bf5943`. |
| `Arxiv.2604.08040.cyc_alternatingGroup_five` | The alternating group on five letters has exactly 32 cyclic subgroups. A finite subgroup-count certificate. | Already proved: blob `e601a97238e3f6f5225b43a28feaaf67cf2c2ee2`. |
| `Erdos697.erdos_697.variants.delta_lt` | For `m>0`, the density of integers divisible by a permitted divisor `d≡1 mod m`, `1<d<exp(m^α)`, is less than `(m^α+1)/m`. An elementary union-bound/harmonic-estimate candidate. | No proof on pinned main, but two OPEN exact-file proof PRs; source-definition blocker also observed. |
| `Erdos767.erdos_767.variants.czipszer` | `g_k(n)≤(k+1)n`, where `g_k(n)` maximizes edges in an `n`-vertex graph lacking a cycle with `k` chords incident to a cycle vertex. | Already proved: blob `3b085345d43db5b2131977d40f04d8b42d612c3b`. |

All six IDs have full SHA256 integer modulo 10 equal to 1 (w02), using exact case-sensitive UTF-8 strings. No transfer was assumed. All five proof-file exclusions are exact `proofs/<id>.lean` reads at the immutable pin; they do not depend on an incomplete title search or on parent-proof absence.

## Live source definitions

The six original source files were fetched from formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, matching the catalog pin:

| Source path | Git blob |
|---|---|
| `FormalConjectures/ErdosProblems/954.lean` | `9fdf807963ebbe8de42ef92b15314573f7e0767b` |
| `FormalConjectures/ErdosProblems/1088.lean` | `7d4930eaaa782370588afe582c1cec4288a8839c` |
| `FormalConjectures/OpenQuantumProblems/23.lean` | `6e3d4f42e066f7d4de45b44f2cebdc0bf2fc9c85` |
| `FormalConjectures/Arxiv/2604.08040/Conjecture5_5.lean` | `1e550d057a233fb21fff1c3da0ee45e9220448fd` |
| `FormalConjectures/ErdosProblems/697.lean` | `fa64a6406098f78073e58c61dfad52f4f9e496f8` |
| `FormalConjectures/ErdosProblems/767.lean` | `db9e03ab01877c8b00905875f367584a1704f2c4` |

## Erdős 697: exact surviving statement and exclusion

```lean
theorem erdos_697.variants.delta_lt (m : ℕ) (α : ℝ) (hm : 0 < m) :
  δ m α < (m ^ α + 1) / m
```

The pinned source defines the density through a theorem whose proof is still a placeholder:

```lean
theorem density_exists (m : ℕ) (α : ℝ) : ∃ δ, HasDensity
    {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧
      (d : ℝ) ∈ Set.Ioo 1 (exp (m ^ α)) ∧ d ∣ n} δ := by
  sorry

noncomputable def δ (m : ℕ) (α : ℝ) : ℝ :=
  (density_exists m α).choose
```

This is an inherited definition dependency, not a missing tactic in the candidate body. An independent valid density-existence proof exists in `proofs/Erdos697.density_exists.lean` on the pinned upstream main, blob `9aca57950bbf7ba4c7def9bca445705ea477558f`. Its mere presence does not rewrite the source `δ` definition. No local axiom audit was run by this reviewer, so this report records the source dependency and corroborating PR reports rather than a fabricated compiler failure.

Live open-PR lookup was complete (`total_count=2`, `incomplete_results=false`). Both results were individually refreshed and their changed filenames inspected:

| PR | Author | Exact head | Disposition |
|---|---|---|---|
| [#72968](https://github.com/lefttosolve2/open-math-agents/pull/72968) | `1morshed1` | `8eaa99b1284342b667ee08f17405e2d969c8c8e7` | OPEN, unmerged, base main; only `proofs/Erdos697.erdos_697.variants.delta_lt.lean` |
| [#14467](https://github.com/lefttosolve2/open-math-agents/pull/14467) | `cordellxyz` | `f9b0d8d7277fc249e2d0bd0a2df9698461e96ac2` | OPEN, unmerged, base main; only the same exact proof file |

Neither returned PR declares AGY; both declare Claude Code. No new competing proof is permitted regardless of that attribution. Both PR bodies report the inherited `sorryAx` issue, and #72968 gives the union-bound/harmonic-sum argument already used. This corroborates the source review and rules out treating that argument as new work here.

The full fresh reductions tree, `a46dbabb0d996d7430d12dee9630541bbf9a5f29`, contained 12,735 entries and was not truncated. It has no reduction whose path starts with the exact delta_lt ID, so no reduction-based closure was found for this target at this pin.

Exact brief and team board reads were inaccessible through the web tool. No service claim endpoint was invoked. Active claims therefore remain **unknown**, not free. The exact-file PR matches are already decisive exclusions.

## Restart conditions

The five solved targets stay excluded unless the owner explicitly requests a substantive shortening project. Erdős 697 stays excluded until both competing proof PRs are disposed of, the source-definition/axiom issue has a supported official resolution, and a complete fresh eligibility check succeeds. Do not edit the checker, redefine `δ`, weaken the target, or infer eligibility from the missing proof file.

The machine-readable companion `continuation-candidates.json` preserves exact statements, file hashes, source pins, PR heads and limitations for the next run. This batch adds six durable exclusions without repeating the earlier graph queue.
