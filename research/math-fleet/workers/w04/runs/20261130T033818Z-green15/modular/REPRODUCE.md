# Reproduce the exact Green14 H1 kernel proof

The final theorem is `OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1.H1`. The complete source consists of Common, 215 unconditional terminal proofs and Main. A separate Pilot file checks the endpoint transfer conditional on 214 remaining terminals; it is not imported by Main.

These commands reconstruct the complete source from files committed in this research checkpoint. The hosted pilot artifact is not required for reproduction. Use a checkout of `tharunekam/open-math-agents` at the commit containing this document, a C++20 compiler, Python 3 and the pinned Lean toolchain. The generated sources occupy approximately 76 MB. The Lean environment requires substantially more disk space and roughly 10 GB of memory per active compilation. The CI run compiles eight batches concurrently on separate machines.

## Reconstruct and authenticate the source

Run from the repository root. Set `OMA_WORK` to a new writable directory outside the repository.

```sh
set -euo pipefail
export OMA_RUN=research/math-fleet/workers/w04/runs/20261130T033818Z-green15
export OMA_WORK=/tmp/open-math-green14-h1
mkdir -p "$OMA_WORK"

g++ -std=c++20 -O3 -march=native "$OMA_RUN/solve.cpp" -o "$OMA_WORK/solve"
"$OMA_WORK/solve" "$OMA_WORK/trace112.u16" 112
g++ -std=c++20 -O3 -march=native "$OMA_RUN/replay_green14.cpp" -o "$OMA_WORK/replay"
"$OMA_WORK/replay" H1 "$OMA_WORK/trace112.u16"

python3 "$OMA_RUN/diagnostics/abstract_checker.py" \
  "$OMA_RUN/attempt3/Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.lean" \
  "$OMA_WORK/repaired-ninebit.lean"
python3 "$OMA_RUN/modular/generate.py" \
  "$OMA_WORK/repaired-ninebit.lean" \
  "$OMA_WORK/trace112.u16" \
  "$OMA_RUN/modular/inputs/Green15DirectCut82Standalone.lean" \
  "$OMA_WORK/generated"
```

The ordinary solver returns a trace, not a proof assumption. The independent arithmetic replayer checks the entire trace. The generator rejects any input whose SHA-256 differs from its frozen value. Its output manifest authenticates every generated source file and the intervals of native records represented by its checks and joins.

| Object | SHA-256 |
| --- | --- |
| Solver | `eb2529e6cbcb54a5f02751de6702e7c316958e6f0aec6c0b72cdd8a473a22676` |
| Independent replay | `6318555c35e54de1d255100f5676e06eb28a3a6aa52f9dc84ed9b441b6ea6038` |
| Native trace | `57ba22b6d775d76e5573af80a37f7a1a8a510e9afa7baac5b1dc6234e82ccb16` |
| Abstract soundness repair script | `5180d245785b03544f1847e63a0fed16c350642da5f9fd986f7bc4852ffbb26c` |
| Repaired nine-bit input | `b3e60a2b09b537e2814a3126c3f7bae5969143bff82ba812d213b88c25c4246b` |
| Direct cut-82 input | `ee3d3f59cd285c906ba74ff31bfb31ffc6be79f42cc06885944c02dc8a1bf30c` |
| Module generator | `57506d755c5326b284cfdefc5b98df76d4eab142f58de0f4b6764fd7552586d2` |
| Complete generated manifest | `2ae0a6a2f1c3faff9373d653b8ef078cb6508d5aedd63913979adcfc2e462f80` |
| Common module | `d08033552cfb28043ac8ad819e91b9d53e4701ad6b1504ad6c0d79d5fc8b3ae4` |
| Cut082 module | `5ad3ddb3a49e0278bbffc8141d83e353c8e570e992ff613973f476b5a053a2a7` |
| Conditional Pilot | `1b92c64a90fbc38888313ce236536ee525e7821c2bf957df524fb98b190db8ff` |
| Unconditional Main | `95ac2f58f70a52fc53d75413489bc6a47bf3464b6b3cb2c03467b2d251af1b61` |

The full certificate represents 10,875,411 native records: 10,868,975 in 6,242 direct kernel checks, 6,220 explicit internal joins and 216 outer actions. Each direct check contains at most 2,998 records. The manifest lists all 215 terminal IDs, their exact source hashes, every packed record interval, and 16 disjoint batches of 13 or 14 terminals.

## Prepare the exact imported statements

The imported catalog snapshot is `1802130f1dd8e2b387fb77e9475d80218d2ddf04`. The formal-conjectures snapshot is `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and Lean v4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.

```sh
git worktree add --detach "$OMA_WORK/catalog" 1802130f1dd8e2b387fb77e9475d80218d2ddf04
git clone https://github.com/google-deepmind/formal-conjectures "$OMA_WORK/fc"
git -C "$OMA_WORK/fc" checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53
export OMA_FC="$OMA_WORK/fc"

python3 - <<'PY'
import os, re, shutil
from pathlib import Path
catalog = Path(os.environ['OMA_WORK']) / 'catalog'
project = Path(os.environ['OMA_FC'])
for folder, lib, prefix in [('reductions', 'OMAReductions', 'R_'),
                            ('statements', 'OMAStatements', 'S_')]:
    (project / lib).mkdir(exist_ok=True)
    for source in sorted((catalog / folder).glob('*.lean')):
        module = prefix + re.sub(r'[^A-Za-z0-9]', '_', source.stem) + '.lean'
        shutil.copyfile(source, project / lib / module)
    with (project / 'lakefile.toml').open('a') as stream:
        stream.write('\n[[lean_lib]]\nname = "' + lib + '"\nglobs = ["' + lib + '.+"]\n')
shutil.copytree(Path(os.environ['OMA_WORK']) / 'generated' / 'Green15H1',
                project / 'Green15H1')
shutil.copyfile(Path(os.environ['OMA_WORK']) / 'generated' / 'manifest.json',
                project / 'manifest.json')
PY

cd "$OMA_FC"
lake exe cache get
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
lake env lean --version
lake build OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1
```

An imported statement file may contain the catalog's original `sorry` placeholder. The decisive check is that the newly proved final theorem has no dependency on `sorryAx` or any other unapproved axiom. No imported conjecture is used as a proof premise by the final certificate.

## Compile the full proof and a fresh imported guard

The following serial commands check every dependency. They do not impose the catalog's separate single-file time limit. The reviewed hosted runner performs the same work in parallel batches with source, object and log hashes, explicit terminal type checks and allowed-axiom audits.

```sh
set -euo pipefail
mkdir -p .lake/build/lib/lean/Green15H1
lake env lean -j1 -DElab.async=false -M10000 \
  -o .lake/build/lib/lean/Green15H1/Common.olean Green15H1/Common.lean
for source in Green15H1/Cut*.lean; do
  stem=$(basename "$source" .lean)
  lake env lean -j1 -DElab.async=false -M10000 \
    -o ".lake/build/lib/lean/Green15H1/$stem.olean" "$source"
done
lake env lean -j1 -DElab.async=false -M10000 \
  -o .lake/build/lib/lean/Green15H1/Main.olean Green15H1/Main.lean

cat > Green15FinalGuard.lean <<'LEAN'
import Green15H1.Main
#check (_root_.OMA.solution :
  _root_.OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1.H1)
#print axioms _root_.OMA.solution
LEAN
lake env lean -j1 -DElab.async=false -M10000 Green15FinalGuard.lean
```

Every compile must exit zero. The final guard must print the exact target type and only `propext`, `Classical.choice` and `Quot.sound`. It must not report `sorryAx`, `Lean.ofReduceBool`, or any extra axiom. Main has no remaining cut hypotheses.

The complete hosted verification uses [run 46362408453](https://github.com/tharunekam/open-math-agents/actions/runs/46362408453) at commit `8afe98ba8bb11677423b6ebf3de8a5b2ab9ded1f`. The source inventory, workflow, reviewed orchestrators and run receipts are recorded beside this document. That workflow rebuilds Common, verifies each terminal from source, authenticates the sixteen batch receipts, and then compiles Main and its independent import guard.

The unchanged catalog gate separately requires a single proof file under its size limit and permits only specified imports. This multi-module proof does not itself satisfy that packaging rule. A mathematical kernel verdict and a catalog acceptance verdict are recorded separately.
