#!/usr/bin/env bash
# Replay the proposed statement and its proof without changing the catalogue.
set -euo pipefail
source_dir=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:?Pass the pinned formal-conjectures checkout path}" && pwd)
temp_parent=${TMPDIR:-/tmp}
if [[ ! -d "$temp_parent" ]]; then temp_parent=$source_dir; fi
run_dir=$(mktemp -d "$temp_parent/mo259173-replay.XXXXXXXX")
trap 'rm -rf "$run_dir"' EXIT
mkdir "$run_dir/OMAStatements"
cp "$source_dir/statements/mo-259173-ideal-degree.lean" \
  "$run_dir/OMAStatements/S_mo_259173_ideal_degree.lean"
cp "$source_dir/proofs/mo-259173-ideal-degree.lean" "$run_dir/Submission.lean"
cat >> "$run_dir/Submission.lean" <<'LEAN'

example : type_of% @_root_.OMA.S_mo_259173_ideal_degree.main := _root_.OMA.solution
#print axioms OMA.solution
LEAN
cd "$project"
lake env bash -eu -o pipefail -c '
  cd "$1"
  export LEAN_PATH="$1:$LEAN_PATH"
  lean --version
  lean -o OMAStatements/S_mo_259173_ideal_degree.olean \
    OMAStatements/S_mo_259173_ideal_degree.lean
  lean -DwarningAsError=true -o Submission.olean Submission.lean | tee proof.log
  grep -Fxq "'\''OMA.solution'\'' depends on axioms: [propext, Classical.choice, Quot.sound]" proof.log
' replay "$run_dir"
