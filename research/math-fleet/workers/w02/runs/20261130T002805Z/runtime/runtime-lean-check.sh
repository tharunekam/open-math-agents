#!/usr/bin/env bash
set -euo pipefail
source /workspace/scratch/5cdebe249a4b/runtime-env.sh
cd "$task_runtime/mathlib"
lake env lean "$1"
