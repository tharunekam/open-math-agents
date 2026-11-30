#!/usr/bin/env bash
set -euo pipefail
case "${1:-}" in
  fetch)
    test "$GITHUB_REF" = refs/heads/research/continuation-proof-review-20261130
    sudo mkdir -p /mnt/oma
    sudo chown "$(id -u):$(id -g)" /mnt/oma
    git init -q "$OMA_FC"
    git -C "$OMA_FC" remote add origin https://github.com/google-deepmind/formal-conjectures
    git -C "$OMA_FC" fetch -q --depth 1 origin 9097e2f90e66d2f6244209cb1c07f7120d17ec53
    git -C "$OMA_FC" checkout -q FETCH_HEAD
    ;;
  ready)
    echo "$ELAN_HOME/bin" >> "$GITHUB_PATH"
    if [ "${2:-}" = true ]; then exit 0; fi
    if [ ! -x "$ELAN_HOME/bin/lake" ]; then
      curl -sSfL --retry 3 --connect-timeout 20 --max-time 90 https://raw.githubusercontent.com/leanprover/elan/3cc76985a1becb3c03cd65c1c5007e6f186ae474/elan-init.sh -o /mnt/oma/elan-init.sh
      echo 'a620ff1641616222c8d37c54845492004bb84d6877cdbc944dd65c1aa685bf53  /mnt/oma/elan-init.sh' | sha256sum -c -
      timeout --kill-after=10s 180s sh /mnt/oma/elan-init.sh -y --default-toolchain none
    fi
    cd "$OMA_FC"
    timeout --kill-after=10s 600s "$ELAN_HOME/bin/lake" exe cache get
    ;;
  *) echo 'Expected fetch or ready' >&2; exit 2 ;;
esac
