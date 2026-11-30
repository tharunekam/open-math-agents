#!/usr/bin/env bash
# Public library bootstrap for an isolated, disposable CI runtime only.
# Device verification uses the separate offline runner and never calls this file.
set -euo pipefail

if [[ $# -ne 2 || "$1" != "--ci-runtime" ]]; then
  echo 'usage: bootstrap_mathlib.sh --ci-runtime ABSOLUTE_EMPTY_RUNTIME' >&2
  exit 2
fi
if [[ "${GITHUB_ACTIONS:-}" != true || "${GITHUB_REPOSITORY:-}" != tharunekam/open-math-agents ]]; then
  echo 'This bootstrap is restricted to GitHub Actions in tharunekam/open-math-agents.' >&2
  exit 2
fi

task_runtime="$2"
if [[ "$task_runtime" != "$GITHUB_WORKSPACE/w07_runtime" ]]; then
  echo 'Unexpected CI runtime location.' >&2
  exit 2
fi
task_project="$task_runtime/project"
export ELAN_HOME="$task_runtime/elan"
mkdir -p "$task_project" "$task_runtime/bootstrap"

# These are standard public proof-library dependencies, not a second project checkout.
cat > "$task_project/lean-toolchain" <<'EOF'
leanprover/lean4:v4.33.1
EOF
cat > "$task_project/lakefile.toml" <<'EOF'
name = "w07_verification"
version = "0.1.0"
defaultTargets = []

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4"
rev = "0df444a360eaa60ab8c11dca51a86af692955474"
EOF

if [[ "${W07_CACHE_HIT:-false}" != true ]]; then
  curl -fsSL --retry 3 --retry-delay 5 --max-time 90 \
    https://raw.githubusercontent.com/leanprover/elan/3cc76985a1becb3c03cd65c1c5007e6f186ae474/elan-init.sh \
    -o "$task_runtime/bootstrap/elan-init.sh"
  task_installer_sha=$(sha256sum "$task_runtime/bootstrap/elan-init.sh")
  if [[ "${task_installer_sha%% *}" != a620ff1641616222c8d37c54845492004bb84d6877cdbc944dd65c1aa685bf53 ]]; then
    echo 'Pinned Elan installer hash mismatch.' >&2
    exit 2
  fi
  sh "$task_runtime/bootstrap/elan-init.sh" -y --no-modify-path --default-toolchain none
  (
    cd "$task_project"
    "$ELAN_HOME/bin/lake" update
    "$ELAN_HOME/bin/lake" exe cache get
  )
fi

task_mathlib="$task_project/.lake/packages/mathlib"
task_mathlib_head=$(git -C "$task_mathlib" rev-parse HEAD)
if [[ "$task_mathlib_head" != 0df444a360eaa60ab8c11dca51a86af692955474 ]]; then
  echo 'Pinned Mathlib revision mismatch.' >&2
  exit 2
fi
task_lean="$ELAN_HOME/toolchains/leanprover--lean4---v4.33.1/bin/lean"
if [[ ! -x "$task_lean" || ! -f "$task_mathlib/.lake/build/lib/lean/Mathlib.olean" ]]; then
  echo 'The pinned native compiler or prebuilt Mathlib import is unavailable.' >&2
  exit 2
fi
"$task_lean" --version
printf 'Public Mathlib library revision: %s\n' "$task_mathlib_head"
