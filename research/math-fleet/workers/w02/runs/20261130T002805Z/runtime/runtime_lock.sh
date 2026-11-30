#!/usr/bin/env bash
# One workspace runtime, one advisory lock. All participating callers must use it.
set -euo pipefail
[[ $# -ge 4 ]] || { echo 'usage: runtime_lock.sh exclusive|shared /absolute/runtime -- command [args...]' >&2; exit 2; }
mode=$1
runtime_dir=$2
shift 2
[[ $runtime_dir == /* && $runtime_dir != / && $1 == -- ]] || { echo 'invalid runtime or separator' >&2; exit 2; }
shift
[[ $mode == exclusive || $mode == shared ]] || { echo 'invalid lock mode' >&2; exit 2; }
mkdir -p "$runtime_dir"
if [[ $mode == exclusive ]]; then
  exec flock --exclusive --timeout 30 --conflict-exit-code 75 "$runtime_dir/runtime.lock" "$@"
else
  exec flock --shared --timeout 30 --conflict-exit-code 75 "$runtime_dir/runtime.lock" "$@"
fi
