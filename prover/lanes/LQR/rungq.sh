#!/bin/sh
# rungq.sh IDS CAP OUT LOG [opts]: repeat rgrowq.py (one growth run per invocation, each <= 20 min) until the list is done
while true; do
  nice -n 10 timeout 1195 python3 rgrowq.py "$1" "$2" "$3" $5 $6 >> "$4" 2>&1
  rc=$?
  [ $rc -eq 0 ] && break
  [ $rc -ne 3 ] && [ $rc -ne 124 ] && { echo "rc $rc" >> "$4"; break; }
done
