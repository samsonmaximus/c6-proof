#!/bin/sh
# runq.sh IDS CAP OUT LOG : repeat rsumq.py (each invocation <= 20 min) until the list is done
while true; do
  nice -n 10 timeout 1190 python3 rsumq.py "$1" "$2" "$3" budget=1100 $5 >> "$4" 2>&1
  rc=$?
  [ $rc -eq 0 ] && break
  [ $rc -ne 3 ] && [ $rc -ne 124 ] && { echo "rc $rc" >> "$4"; break; }
done
