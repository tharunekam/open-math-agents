# Exact geometry dependency setup

Run after the existing compiler/environment check and before compiling the local helpers:

```sh
python3 -I review/research/math-fleet/recovery/20261130/hosted/prepare_geometry.py
```

The interface uses the existing workflow environment:

| Input | Meaning |
|---|---|
| `GITHUB_WORKSPACE` | Contains the pinned `w08-source` checkout and the `helper-evidence` output directory |
| `GITHUB_REPOSITORY` | Must equal `tharunekam/open-math-agents` |
| `OMA_FC` | Pinned isolated formal-conjectures checkout; default `/mnt/oma/fc` |
| `ELAN_HOME` | Existing pinned Lean/Lake installation; default `/mnt/oma/elan` |

The source checkout must be at `9022c04362ddea54f83818720ab39cf3251986c7`, have only the expected HTTPS origin for this fork, and contain the two requested reduction files. Both the exact commit tree entries and their actual working-file Git blob hashes are checked:

- `reductions/Erdos827.erdos_827.variants.n_five_le.R1.lean`: `b148a6f5eda651dda96e6687c9f37e4ff36b2f66`.
- `reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R1.lean`: `e23a6b8d42c153db20905ce35cf8bcd7a39c7c1f`.

Bytes are copied unchanged to the canonical `OMAReductions/R_*.lean` names. The script accepts only the pinned original `lakefile.toml` or that exact file with its one canonical `OMAReductions` library stanza appended. Conflicting configuration, unexpected generated-library files, changed package manifests, wrong dependency revisions, or changed source bytes fail closed.

The script acquires an exclusive POSIX flock on `OMA_FC/../runtime.lock` itself. **Do not wrap it in another lock acquisition.** The same lock protects setup, `lake build OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R1`, and the subsequent axiom probe. The lock wait is 30 seconds, the build limit is 900 seconds, and the probe limit is 120 seconds. Timed-out build/probe process groups are terminated before releasing the lock. This fits a bounded 20-minute workflow step under normal metadata-operation timing.

The post-build probe imports the generated module and prints actual axioms for `Erdos827Fan.complete_block` and `Erdos827Fan.radius_coloring`. Exactly one report for each is required; only `propext`, `Classical.choice`, and `Quot.sound` are allowed. Unused placeholder-backed target declarations in the imported FC827 module are not treated as dependencies of these helpers, but any actual forbidden transitive dependency is rejected without a skip rule.

Evidence is written under `helper-evidence`:

- `geometry-environment.json`: exact source paths, blobs and SHA256 hashes; package/compiler pins; installed configuration hashes; command arguments, exit codes, timing, full-log hashes, compiled dependency hashes, and parsed helper axioms. `status` becomes `built` only after both build and axiom probe pass.
- `geometry/`: exact copied source evidence, the generated probe, `build.log`, and `axioms.log`.
- `fault-geometry.json`: emitted on failure, alongside `geometry-environment.json` with `status: failed`.

No compiler is installed, no cache is saved, no project checker is invoked, and no repository is fetched, committed, pushed, or reset by this script. It uses the isolated pinned public dependency checkout already provided by the workflow. Its evidence is dependency-build/helper-audit evidence, never an official catalogue verdict or a claim that the new GeometryBridge itself compiled.
