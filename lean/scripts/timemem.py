#!/usr/bin/env python3
"""timemem.py CMD ARGS... : runs the command, prints its output, then one line
TIMEMEM wall_s user_s sys_s maxrss_MB exit_code   (peak resident memory of the child)."""
import sys, time, resource, subprocess
t0 = time.time()
r = subprocess.run(sys.argv[1:])
t1 = time.time()
ru = resource.getrusage(resource.RUSAGE_CHILDREN)
print('TIMEMEM wall %.2f user %.2f sys %.2f maxrss_MB %.0f exit %d' % (t1 - t0, ru.ru_utime, ru.ru_stime, ru.ru_maxrss / 1024.0, r.returncode), flush=True)
sys.exit(r.returncode)
