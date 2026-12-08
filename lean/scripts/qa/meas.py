#!/usr/bin/env python3
"""meas.py LABEL CMD...: run CMD, print one JSON line {label, wall_s, maxrss_mb, rc} (peak RSS of the largest child)."""
import sys, time, subprocess, resource, json
t = time.time(); rc = subprocess.call(sys.argv[2:])
ru = resource.getrusage(resource.RUSAGE_CHILDREN)
print(json.dumps(dict(label=sys.argv[1], wall_s=round(time.time() - t, 2), cpu_s=round(ru.ru_utime + ru.ru_stime, 2),
                      maxrss_mb=round(ru.ru_maxrss / 1024, 1), rc=rc)), flush=True)
sys.exit(rc)
