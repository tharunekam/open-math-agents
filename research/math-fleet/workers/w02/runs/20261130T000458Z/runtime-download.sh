#!/usr/bin/env bash
set -euo pipefail
task_runtime=/workspace/scratch/5cdebe249a4b/runtime-lean-4.33.1
mkdir -p "$task_runtime/downloads" "$task_runtime/logs"
task_archive="$task_runtime/downloads/lean-4.33.1-linux.tar.zst"
curl --fail --location --silent --show-error --connect-timeout 20 --max-time 900 https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst --output "$task_archive.partial"
mv "$task_archive.partial" "$task_archive"
printf '%s  %s\n' 890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235 "$task_archive" | sha256sum --check
zstd -d -c "$task_archive" | tar -tvf - > "$task_runtime/logs/compiler-archive-inventory.txt"
du -h "$task_archive"
