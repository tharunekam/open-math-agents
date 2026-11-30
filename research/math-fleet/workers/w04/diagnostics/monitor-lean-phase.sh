#!/usr/bin/env bash
set -uo pipefail
phase=$1
shift
rm -f green14-last-stage.txt
"$@" > >(tee "${phase}.log") 2>&1 &
child_pid=$!
(
  while kill -0 "$child_pid" 2>/dev/null; do
    date -u +%Y-%m-%dT%H:%M:%SZ
    if [ -f green14-last-stage.txt ]; then echo "last_completed_stage=$(cat green14-last-stage.txt)"; fi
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
if [ -f green14-last-stage.txt ]; then echo "last_completed_stage=$(cat green14-last-stage.txt)"; else echo "no_stage_sentinel_written"; fi
exit "$phase_rc"
