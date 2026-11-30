#!/usr/bin/env bash
set -euo pipefail
task_runtime=/workspace/scratch/5cdebe249a4b/runtime-lean-4.33.1
task_archive="$task_runtime/downloads/lean-4.33.1-linux.tar.zst"
printf '%s  %s\n' 890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235 "$task_archive" | sha256sum --check
tar --zstd -xf "$task_archive" -C "$task_runtime"
"$task_runtime/lean-4.33.1-linux/bin/lean" --version
rm "$task_archive"
export PATH="$task_runtime/lean-4.33.1-linux/bin:$PATH"
export MATHLIB_NO_CACHE_ON_UPDATE=1
mkdir -p "$task_runtime/tmp" "$task_runtime/cache"
export TMPDIR="$task_runtime/tmp"
export XDG_CACHE_HOME="$task_runtime/cache"
export MATHLIB_CACHE_DIR="$task_runtime/cache/mathlib"
git init --quiet "$task_runtime/mathlib"
git -C "$task_runtime/mathlib" remote add origin https://github.com/leanprover-community/mathlib4.git
git -C "$task_runtime/mathlib" fetch --no-tags --depth 1 origin 0df444a360eaa60ab8c11dca51a86af692955474
git -C "$task_runtime/mathlib" checkout --quiet --detach FETCH_HEAD
git -C "$task_runtime/mathlib" rev-parse HEAD
df -B1 "$task_runtime"
