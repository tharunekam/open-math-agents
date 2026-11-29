#!/usr/bin/env bash
# Restore the audited 2026-11-29 Lean environment inside one absolute workspace directory.
# No credentials, global HOME changes, system installation, claims, or submissions.
set -euo pipefail

usage() {
  cat <<'EOF'
Usage: bash bootstrap_lean.sh [--check-ready] /absolute/workspace/runtime [Lean.Module]

Default module: FormalConjecturesUtil
Example module: OMAReductions.R_Erdos142_erdos_142_variants_lower_R20

The normal mode restores pinned repositories, the SHA256-verified official Lean
compiler, official Mathlib cache, and the requested module. An already-ready
environment uses lake --no-build and makes no download request. --check-ready
never downloads or builds; it fails if the requested environment is incomplete.

All files, packages, caches, logs and temporary files remain under runtime.
Network failures stop setup; this script does not change endpoints or credentials.
The repository pins reproduce this audit and must be reviewed against the current
official catalog before any future submission. A ready runtime is not a proof verdict.
EOF
}
fail() { printf 'bootstrap: %s\n' "$*" >&2; exit 1; }
MODE=prepare
if [[ ${1:-} == --help || ${1:-} == -h ]]; then usage; exit 0; fi
if [[ ${1:-} == --check-ready ]]; then MODE=check; shift; fi
[[ $# -ge 1 && $# -le 2 ]] || { usage >&2; exit 2; }
RUNTIME=$1
TARGET=${2:-FormalConjecturesUtil}
[[ $RUNTIME == /* && $RUNTIME != / ]] || fail 'runtime must be an absolute workspace subdirectory'
[[ $TARGET =~ ^[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*$ ]] || fail 'invalid Lean module name'
for tool in bash git curl python3 tar zstd sha256sum flock; do
  command -v "$tool" >/dev/null || fail "required existing tool is missing: $tool (no system installation attempted)"
done
[[ $(uname -s) == Linux && $(uname -m) == x86_64 ]] || fail 'this pinned compiler is for Linux x86_64'
if [[ $MODE == check && ! -d $RUNTIME ]]; then fail 'runtime does not exist'; fi
mkdir -p "$RUNTIME"
RUNTIME=$(cd "$RUNTIME" && pwd -P)
exec 9>"$RUNTIME/bootstrap.lock"
flock -n 9 || fail 'another bootstrap holds this runtime lock'
mkdir -p "$RUNTIME/logs" "$RUNTIME/tmp" "$RUNTIME/cache/mathlib" "$RUNTIME/curl-config"
export TMPDIR="$RUNTIME/tmp"

LEAN_VERSION=4.33.1
LEAN_COMMIT=819816b2e0a3bf405af45ae5c7af2491d8f5bee6
LEAN_SHA256=890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235
OMA_PIN=997e250e2ff63427d0b364ed986f2ab40a5562c9
FC_PIN=9097e2f90e66d2f6244209cb1c07f7120d17ec53
MATHLIB_PIN=0df444a360eaa60ab8c11dca51a86af692955474
LEAN_ROOT="$RUNTIME/lean-$LEAN_VERSION-linux"
FC_ROOT="$RUNTIME/formal-conjectures"
OMA_ROOT="$RUNTIME/open-math-agents"

# Limit parallel transfer volume through curl's own supported configuration.
# This does not disable Mathlib cache hash verification or select a different cache.
printf 'parallel-max = 2\n' > "$RUNTIME/curl-config/.curlrc"
export CURL_HOME="$RUNTIME/curl-config"
if [[ ! -x $LEAN_ROOT/bin/lean || ! -x $LEAN_ROOT/bin/lake ]]; then
  [[ $MODE == prepare ]] || fail 'pinned Lean compiler is missing'
  ARCHIVE="$RUNTIME/lean-$LEAN_VERSION-linux.tar.zst"
  if [[ ! -f $ARCHIVE ]]; then
    printf 'Downloading official Lean %s compiler...\n' "$LEAN_VERSION"
    curl --fail --location --connect-timeout 30 --max-time 1800 \
      "https://github.com/leanprover/lean4/releases/download/v$LEAN_VERSION/lean-$LEAN_VERSION-linux.tar.zst" \
      --output "$ARCHIVE.partial" || fail 'official compiler download failed; no alternate endpoint attempted'
    mv "$ARCHIVE.partial" "$ARCHIVE"
  fi
  printf '%s  %s\n' "$LEAN_SHA256" "$ARCHIVE" | sha256sum --check --status || fail 'official compiler archive SHA256 mismatch'
  tar --zstd -xf "$ARCHIVE" -C "$RUNTIME"
fi
LEAN_ID=$("$LEAN_ROOT/bin/lean" --version)
[[ $LEAN_ID == *"version $LEAN_VERSION,"* && $LEAN_ID == *"commit $LEAN_COMMIT,"* ]] || fail 'Lean executable version or commit differs from the audited compiler'

ensure_checkout() {
  local dest=$1 url=$2 pin=$3 sparse=$4 have remote
  if [[ ! -d $dest/.git ]]; then
    [[ $MODE == prepare ]] || fail "missing checkout: $dest"
    [[ ! -e $dest ]] || fail "refusing to overwrite a non-repository directory: $dest"
    git init --quiet "$dest"
    git -C "$dest" remote add origin "$url"
    if [[ $sparse == yes ]]; then
      git -C "$dest" sparse-checkout init --cone
      git -C "$dest" sparse-checkout set tools data reductions statements
    fi
    git -C "$dest" fetch --quiet --no-tags --depth 1 origin "$pin" || fail "official git fetch failed for $url; no alternate endpoint attempted"
    git -C "$dest" checkout --quiet --detach FETCH_HEAD
  fi
  have=$(git -C "$dest" rev-parse HEAD)
  remote=$(git -C "$dest" remote get-url origin)
  [[ $have == "$pin" ]] || fail "existing checkout differs from the required revision: $dest (left untouched)"
  [[ ${remote%.git} == ${url%.git} ]] || fail "existing checkout has an unexpected origin: $dest (left untouched)"
}
ensure_checkout "$OMA_ROOT" https://github.com/lefttosolve2/open-math-agents.git "$OMA_PIN" yes
ensure_checkout "$FC_ROOT" https://github.com/google-deepmind/formal-conjectures.git "$FC_PIN" no
git -C "$OMA_ROOT" diff --quiet HEAD -- tools data reductions statements VERIFY.md || fail 'official checker, catalog or imported source was edited'
[[ ! -e $OMA_ROOT/tools/step-disproofs-enabled ]] || fail 'unexpected local step-disproof enablement flag; left untouched'
git -C "$FC_ROOT" diff --quiet HEAD -- . ':!lakefile.toml' || fail 'tracked formal-conjectures sources were edited'

# Permit only the library stanzas that the unmodified official checker appends.
# Existing unrelated lakefile edits are preserved and rejected, not overwritten.
python3 - "$OMA_ROOT" "$FC_ROOT" "$FC_PIN" "$MATHLIB_PIN" <<'PY'
import json, pathlib, subprocess, sys
oma, fc = map(pathlib.Path, sys.argv[1:3])
fc_pin, mathlib_pin = sys.argv[3:5]
catalog = json.loads((oma / 'data/catalog.json').read_text())
assert catalog['meta']['upstreamCommit'] == fc_pin, 'catalog pin mismatch'
assert (fc / 'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.33.1', 'toolchain pin mismatch'
manifest = json.loads((fc / 'lake-manifest.json').read_text())
assert next(p['rev'] for p in manifest['packages'] if p['name'] == 'mathlib') == mathlib_pin, 'Mathlib manifest pin mismatch'
base = subprocess.check_output(['git', '-C', str(fc), 'show', 'HEAD:lakefile.toml']).decode()
actual = (fc / 'lakefile.toml').read_text()
assert actual.startswith(base), 'modified lakefile base'
suffix = actual[len(base):]
for lib in ('OMAReductions', 'OMAStatements'):
    suffix = suffix.replace(f'\n[[lean_lib]]\nname = "{lib}"\nglobs = ["{lib}.+"]\n', '', 1)
assert not suffix.strip(), 'unexpected lakefile additions'
PY

{
  printf 'export PATH=%q:"$PATH"\n' "$LEAN_ROOT/bin"
  printf 'export XDG_CACHE_HOME=%q\n' "$RUNTIME/cache"
  printf 'export MATHLIB_CACHE_DIR=%q\n' "$RUNTIME/cache/mathlib"
  printf 'export CURL_HOME=%q\n' "$RUNTIME/curl-config"
  printf 'export TMPDIR=%q\n' "$RUNTIME/tmp"
  printf 'export OMA_FC=%q\n' "$FC_ROOT"
} > "$RUNTIME/env.sh"
source "$RUNTIME/env.sh"

if [[ $MODE == prepare && $TARGET == OMA* ]]; then
  # Match tools/check.sh's module naming and filename order. No source is weakened.
  python3 - "$OMA_ROOT" "$FC_ROOT" <<'PY'
import os, pathlib, re, shutil, sys
oma, fc = map(pathlib.Path, sys.argv[1:3])
lakefile = fc / 'lakefile.toml'
for source, library, prefix in [('reductions', 'OMAReductions', 'R_'), ('statements', 'OMAStatements', 'S_')]:
    if not (oma / source).is_dir():
        continue
    (fc / library).mkdir(exist_ok=True)
    for path in sorted((oma / source).glob('*.lean'), key=lambda p: os.fsencode(p.name)):
        module = prefix + re.sub(r'[^A-Za-z0-9]', '_', path.stem) + '.lean'
        shutil.copyfile(path, fc / library / module)
    contents = lakefile.read_text()
    if f'name = "{library}"' not in contents:
        lakefile.write_text(contents + f'\n[[lean_lib]]\nname = "{library}"\nglobs = ["{library}.+"]\n')
PY
fi

cd "$FC_ROOT"
if lake --no-build build "$TARGET" > "$RUNTIME/logs/ready-check.log" 2>&1; then
  printf 'Ready: %s (reused; no download required).\n' "$TARGET"
else
  [[ $MODE == prepare ]] || fail "module not ready; see $RUNTIME/logs/ready-check.log"
  printf 'Restoring official Mathlib cache; see %s/logs/cache.log\n' "$RUNTIME"
  lake exe cache get > "$RUNTIME/logs/cache.log" 2>&1 || fail "official cache restore failed; see $RUNTIME/logs/cache.log"
  printf 'Building %s; see %s/logs/build.log\n' "$TARGET" "$RUNTIME"
  lake build "$TARGET" > "$RUNTIME/logs/build.log" 2>&1 || fail "module build failed; see $RUNTIME/logs/build.log"
fi
python3 - "$FC_ROOT" <<'PY'
import json, pathlib, subprocess, sys
fc = pathlib.Path(sys.argv[1])
for package in json.loads((fc / 'lake-manifest.json').read_text())['packages']:
    path = fc / '.lake/packages' / package['name']
    actual = subprocess.check_output(['git', '-C', str(path), 'rev-parse', 'HEAD'], text=True).strip()
    assert actual == package['rev'], f"dependency revision mismatch: {package['name']}"
PY
printf 'Environment: source %q\n' "$RUNTIME/env.sh"
printf 'Compiler: %s\n' "$LEAN_ID"
printf 'Checker root: %s\n' "$OMA_ROOT"
printf 'No claim, submission, or proof-acceptance decision was made.\n'
