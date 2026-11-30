# W06 third batch: exact input binding review

**PASS for derived input bindings. All 29 requested source declarations remain uncompiled in this review.** This is an assembly and provenance check; the separately reviewed component mathematics was not re-reviewed.

| Helper | Declarations | Expected paired reports | Binding |
|---|---:|---:|---|
| `leaf-history` | 11 | 22 | Exact match |
| `matching-damage` | 7 | 14 | Exact match |
| `factor-pool` | 4 | 8 | Exact match |
| `parameters-and-credits` | 7 | 14 | Exact match |

The intake manifest is `research/math-fleet/workers/w06/runs/20261130T040719Z/batch3/INTAKE_MANIFEST.json`, SHA-256 `2344a6af94e7012518b99ca39bc9ed83f5ddb4586228899e1fa3bbb293d67d13`.

Every component source, original guard, and review hash was checked. The two combined sources reconstruct byte for byte from a single `import Mathlib` header and their ordered component bodies after import-line removal. Their guards reconstruct by removing only standalone axiom-print lines and adding the documented join separators. Matching-damage preserves its source exactly; factor-pool preserves both previously frozen intake files exactly. No proof statement or proof body changed.

Each declaration map equals the ordered concatenation of component maps. The 29 requested entries comprise 27 theorem declarations and two equivalence definitions; all 58 source/guard names are distinct. The reviewed adapter’s pure assembly and policy functions reproduce every recorded assembled and audit-suffix hash. No compiler or external process was invoked by those checks.

Nine metadata path redactions were verified in both directions: each published file has the recorded published hash, and replacing the session-local prefix with the original session prefix reproduces its recorded original hash. These transformations do not touch source or guard files.

The accompanying JSON records all exact source, guard, assembled, audit, component, and metadata bindings. This report grants no kernel, official-checker, or original-target completion status.
