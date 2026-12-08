#!/usr/bin/env python3
"""rd_build.py TARGET...   (lane L-LEAN-RD)

Builds the given Lake targets one by one under the shared build lock
(`flock .lake/cubes/build.lock nice -n 10 taskset -c 2,3 timeout 3600 lake build T`) and appends
wall time, CPU time and peak RSS of the build (largest descendant) to
prover/lanes/LLEANRD/builds.jsonl.
"""
import sys, os, subprocess, time, resource, json
L = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
REC = os.path.join(L, '..', 'prover', 'lanes', 'LLEANRD', 'builds.jsonl')
if os.environ.get('E811_LOGDIR'):   # rebuild from a fresh clone: keep the lane's records as they are
    REC = os.path.join(os.environ['E811_LOGDIR'], 'rd_builds.jsonl')
env = dict(os.environ, PATH=os.path.expanduser('~/.elan/bin') + ':' + os.environ['PATH'])
for t in sys.argv[1:]:
    # wait for the lock separately, so that the time below is the build alone
    t0 = time.time()
    r0 = resource.getrusage(resource.RUSAGE_CHILDREN)
    p = subprocess.run(['flock', '.lake/cubes/build.lock', 'nice', '-n', '10', 'taskset', '-c', '2,3',
                        'timeout', '3600', 'lake', 'build', t], cwd=L, env=env, capture_output=True, text=True)
    r1 = resource.getrusage(resource.RUSAGE_CHILDREN)
    out = [l for l in p.stdout.splitlines() if 'module system' not in l]
    built = [l for l in out if 'Built ' in l or 'error' in l]
    rec = dict(target=t, ok=p.returncode == 0, wall=round(time.time() - t0, 1),
               cpu=round((r1.ru_utime - r0.ru_utime) + (r1.ru_stime - r0.ru_stime), 1),
               maxrss_mb=round(r1.ru_maxrss / 1024), built=built[-8:])
    open(REC, 'a').write(json.dumps(rec) + '\n')
    print(json.dumps(rec))
    if p.returncode != 0:
        print('\n'.join(out[-60:]))
        sys.exit(1)
