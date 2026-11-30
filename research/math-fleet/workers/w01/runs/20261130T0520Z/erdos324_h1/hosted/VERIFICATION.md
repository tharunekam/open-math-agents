# Erdős 324 H1 — actual hosted verification

The unchanged official checker accepted `Erdos324.erdos_324.R1.H1` in
[run 46363068093](https://github.com/tharunekam/open-math-agents/actions/runs/46363068093),
job `141662408111`, on research source commit `9e41b93757e628026f24341f251f7c466f8ae830`.
The run completed at `2026-11-30T06:04:23Z`.

The proof SHA256 is `ac8eddae3dbe0885e0a71ffdb2909472d2433ed4b24a0434b7ea39a5b7aa4120`.
The actual checker, import build, and proof compilation each exited zero. The compiled
submission is the exact proof followed by this root-qualified guard and the axiom audit:

```lean
example : _root_.OMA.R_Erdos324_erdos_324_R1.H1 := _root_.OMA.solution
#print axioms OMA.solution
```

The actual compiler report is:

```text
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The independent artifact audit passed 147 checks. It verified all 21 entries in the
original checksum manifest, source and compiled bytes, the exact reduction, unchanged
checker/verifier identities, Lean 4.33.1 and all nine pinned package revisions. The
compiled-submission SHA256 is `4dc134cfd6c6913a67004acdafc5f0cf9c5f9195ae13600951292fd9e22a3dea`;
the verification key is `adc52b0ed99d4648657b05a2432c4285b762a07c31c40ce0cd3d0e576ed1f2a8`.

The full actual evidence is preserved unchanged in `evidence/`. `ARCHIVE.json` identifies
the original ZIP. `EXTERNAL_REVIEW_METADATA.json` records the original external report
hash and its narrowly normalized public copy. The report also records the pinned
Formal Conjectures module identity; this checkpoint contains no separate external-source copy.

## Scope

H1 is an unbounded conditional bridge. Given coefficient data satisfying its antecedent,
the proof constructs the finite polynomial, proves its evaluation identity, and handles
the reverse pair order by symmetry. It does not prove that those coefficient data exist.
H2 existence and the parent conjecture remain open. This evidence binds the research
source commit above; any subsequent clean PR check has its own head and evidence.
