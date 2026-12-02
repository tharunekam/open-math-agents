#!/usr/bin/env bash
# Replay the standalone proof and audit in a fresh directory.
set -euo pipefail
source_dir=$(cd "$(dirname "$0")" && pwd)
project_dir=$(cd "${1:?Pass the path to the pinned Mathlib or formal-conjectures checkout}" && pwd)
run_dir=$(mktemp -d "${TMPDIR:-/tmp}/mo259173-standalone.XXXXXXXX")
trap 'rm -rf "$run_dir"' EXIT
cp "$source_dir/FullClassification.lean" "$source_dir/Audit.lean" "$run_dir/"
cd "$project_dir"
lake env bash -euo pipefail -c '
  cd "$1"
  export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
  lean --version
  lean -DwarningAsError=true -o FullClassification.olean FullClassification.lean
  lean -DwarningAsError=true Audit.lean | tee audit.log
  for declaration in MO259173.Positive.full_classification MO259173.Positive.admissible_prime_power MO259173.Negative.prime_power_of_admissible; do
    grep -Fxq "'\''$declaration'\'' depends on axioms: [propext, Classical.choice, Quot.sound]" audit.log
  done
' replay "$run_dir"
