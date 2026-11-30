#!/usr/bin/env bash
set -uo pipefail
phase=$1
shift
"$@" > >(tee "${phase}.log") 2>&1 &
child_pid=$!
(
  while kill -0 "$child_pid" 2>/dev/null; do
    date -u +%Y-%m-%dT%H:%M:%SZ
    free -m
    ps -eo pid,ppid,etime,rss,comm --sort=-rss | head -n 8 || true
    ps -o pid,ppid,etime,rss,args -C lean -C lake || true
    sleep 15
  done
) > >(tee "${phase}-resources.log") 2>&1 &
monitor_pid=$!
trap 'kill "$monitor_pid" 2>/dev/null || true' EXIT
wait "$child_pid"
phase_rc=$?
echo "${phase}_exit=$phase_rc"
exit "$phase_rc"
