# Reproduce the 19 gap-112 case reductions and 56 single-file proofs

The registered theorem is `OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1.H1`. An independent 215-cut modular proof already passed Lean's kernel at that exact type. This archive packages the same endpoint problem as 19 ordinary coloring reductions and 56 self-contained proof candidates. All 19 reduction implications compiled and passed a fresh combined import check. A standalone proof of the largest terminal by action count compiled in 1,198.461 seconds with peak RSS 8,612,820 KiB. Its fresh import took 4.324 seconds. The proof and import reported exactly `propext`, `Classical.choice` and `Quot.sound`. The 56 source files with their final child names and immediate-parent imports have passed the stock source linter. Their separate kernel matrix is run `46372047914`. [Full theorem](https://github.com/tharunekam/open-math-agents/actions/runs/46362408453) · [19 implications](https://github.com/tharunekam/open-math-agents/actions/runs/46369863443) · [Largest terminal](https://github.com/tharunekam/open-math-agents/actions/runs/46366940666) · [56-file matrix](https://github.com/tharunekam/open-math-agents/actions/runs/46372047914)

Each child keeps the registered `Fin 217` coloring, seeds at 108 and 112, three-point blue gap, arithmetic-progression exclusions and endpoint conclusion. It adds explicit original-board color hypotheses. The root considers the color at 74, then at 83 or 77. The 55 binary case splits form 19 reductions with two through four hypotheses. The 56 leaves contain 18,243,243 search actions, divided among 11,376 bounded kernel computations, 11,320 internal two-color splits and 459 forced moves. Each proof file falls between 67,753 and 173,209 bytes. Its guard checks both the named child proposition and the complete literal board statement, then prints the axioms of `OMA.solution`.

## Authenticate and extract the exact sources

Start in a checkout of `tharunekam/open-math-agents` containing this research checkpoint. The following commands use Python 3.11 or newer, Git and a new work directory. The archive contains the two manifests, 75 Lean source files and their 75 guards. Its contents are sufficient for kernel checking without generating any native trace. [Source archive](canonical650k/canonical650k-sources.tar.gz) · [Pinned matrix workflow](https://github.com/tharunekam/open-math-agents/blob/395c43b6410b74470a4ffdd0af6e6be0d4bea779/.github/workflows/w04-green14-diagnostic.yml)

```sh
set -euo pipefail
export WORK=$(mktemp -d)
export PIN=395c43b6410b74470a4ffdd0af6e6be0d4bea779
RUN=research/math-fleet/workers/w04/runs/20261130T033818Z-green15
export ARCHIVE="$PWD/$RUN/modular/canonical650k/canonical650k-sources.tar.gz"
export CAT="$WORK/catalog"
git fetch origin "$PIN"
git worktree add --detach "$CAT" "$PIN"
export TOOLS="$CAT/research/math-fleet/workers/w04/diagnostics"
printf '%s  %s\n' b1e7eed652f004466925eb5ffc04b302e34becef3a9e5a8780c99979005d9f62 "$ARCHIVE" | sha256sum -c -
test "$(git hash-object "$ARCHIVE")" = 9ed194cc36e302d87ec2fcd57ec08a826ce38121
cmp "$ARCHIVE" "$TOOLS/canonical650k-sources.tar.gz"
python3 "$TOOLS/run_canonical650k_leaves.py" unpack --archive "$ARCHIVE" --output "$WORK/sources"
```

The reduction manifest SHA-256 is `5700f7ddafba74a0895f471af995737e117394046964de5cf41eae1591421ea0`. The proof manifest SHA-256 is `69355af01c485109e3c77f9248648225d1c1793878b914e06625d48e3ff9ec11`. `unpack` checks both manifests, the archive digest and its 152 permitted member paths. The later checker rehashes every source and guard. The standalone largest-terminal source has SHA-256 `431cf41d2a49c014d4b383deba3405da85449ea1a325657a3af89aca225928e6`. The corresponding final-import source has SHA-256 `643fdbee7a44fa18e45ec74443120bf541f4e7b8930fb6cdcef3c5b9a9e0c6df`. Its support namespace, its immediate import and the final named declaration identify the precise case in the new reduction tree.

## Compile and audit

Use Linux with GNU `/usr/bin/time`, an installed `elan`/`lake`, ample disk space for Mathlib and around 10 GiB of memory per concurrent process. These commands stage the pinned Lean dependency the same way as the matrix. They build only the existing registered parent before the research runner compiles the 19 new parent modules.

```sh
export FC="$WORK/formal-conjectures"
git init -q "$FC"
git -C "$FC" remote add origin https://github.com/google-deepmind/formal-conjectures
git -C "$FC" fetch -q --depth 1 origin 9097e2f90e66d2f6244209cb1c07f7120d17ec53
git -C "$FC" checkout -q FETCH_HEAD
python3 - <<'PY'
import os, re, shutil
from pathlib import Path
cat, fc = (Path(os.environ[k]) for k in ('CAT', 'FC'))
for folder, lib, prefix in [('reductions','OMAReductions','R_'), ('statements','OMAStatements','S_')]:
    (fc/lib).mkdir(exist_ok=True)
    for source in sorted((cat/folder).glob('*.lean')):
        module = prefix + re.sub(r'[^A-Za-z0-9]', '_', source.stem) + '.lean'
        shutil.copyfile(source, fc/lib/module)
    lake = fc/'lakefile.toml'
    if f'name = "{lib}"' not in lake.read_text():
        with lake.open('a') as f:
            f.write(f'\n[[lean_lib]]\nname = "{lib}"\nglobs = ["{lib}.+"]\n')
PY
(
  cd "$FC"
  lake exe cache get
  test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
  lake env lean --version | grep -F 'version 4.33.1,'
  timeout 1200 lake build OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1
)
```

For a local run, use run ID `0` to label its receipts. Run the sixteen batches sequentially to reuse the same project. The hosted workflow gives each concurrent batch its own project. Each proof has a 1,800-second limit, and each fresh-import guard has a 300-second limit.

```sh
export GITHUB_RUN_ID=0 GITHUB_SHA="$PIN"
RUNNER="$TOOLS/run_canonical650k_leaves.py"
AUDITOR="$TOOLS/run_kernel_batch.py"
python3 "$RUNNER" foundation --inputs "$WORK/sources" --auditor "$AUDITOR" \
  --project "$FC" --catalog "$CAT" --output "$WORK/foundation"
for batch in $(seq -w 0 15); do
  python3 "$RUNNER" batch --inputs "$WORK/sources" --auditor "$AUDITOR" \
    --project "$FC" --foundation "$WORK/foundation" --batch "$batch" \
    --output "$WORK/batches/batch-$batch"
done
python3 "$RUNNER" collect --inputs "$WORK/sources" --auditor "$AUDITOR" \
  --foundation "$WORK/foundation" --receipts "$WORK/batches" --output "$WORK/verified"
```

A successful collection writes `verified/result.json` covering all 56 named and literal child types. Catalog registration is tracked by the ordinary per-file PR workflow. Rebuilding the native partition from scratch is a separate operation requiring the compact four-bit Lean source, the original split-guidance bytes, the measured public frontier and the C++17/GMP search generator. The authenticated archive preserves the complete Lean input produced from those materials. [Pinned source and receipt checker](https://github.com/tharunekam/open-math-agents/blob/395c43b6410b74470a4ffdd0af6e6be0d4bea779/research/math-fleet/workers/w04/diagnostics/run_canonical650k_leaves.py)
