#!/usr/bin/env python3
"""qr_build.py [RES...]   (lane L-LEAN-QR)

Builds the check modules Erdos811/Cert/ClassAQR/R<res>.lean one at a time (all generated ones whose
.olean is missing, or the residues given), each with
  flock lean/.lake/cubes/build.lock nice -n 10 taskset -c 2,3 timeout 3600 lake build MODULE
under scripts/timemem.py; one record per build in prover/lanes/LLEANQR/builds.jsonl.  After a
successful build the module's IR C file (which repeats the included strings) is emptied, as lanes
L-LEAN-RD and L-LEAN-COV did; the module is not precompiled, so the file is not used.
"""
import sys, os, json, subprocess, re, glob
L = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
REC = os.path.join(L, '..', 'prover', 'lanes', 'LLEANQR')
env = dict(os.environ, PATH=os.path.expanduser('~/.elan/bin') + ':' + os.environ['PATH'])
D = os.path.join(L, 'Erdos811', 'Cert', 'ClassAQR')
res = [int(x) for x in sys.argv[1:]] or sorted(
    int(re.match(r'R(\d+)\.lean', os.path.basename(p)).group(1)) for p in glob.glob(os.path.join(D, 'R*.lean'))
    if not os.path.exists(os.path.join(L, '.lake', 'build', 'lib', 'lean', 'Erdos811', 'Cert', 'ClassAQR',
                                       os.path.basename(p)[:-5] + '.olean')))
# records: the lane's builds.jsonl, or E811_LOGDIR/qr_builds.jsonl (rebuild from a fresh clone)
log = open(os.path.join(os.environ['E811_LOGDIR'], 'qr_builds.jsonl') if os.environ.get('E811_LOGDIR') else os.path.join(REC, 'builds.jsonl'), 'a')
for r in res:
    mod = 'Erdos811.Cert.ClassAQR.R%d' % r
    p = subprocess.run(['python3', os.path.join(L, 'scripts', 'timemem.py'), 'flock', os.path.join(L, '.lake', 'cubes', 'build.lock'),
                        'nice', '-n', '10', 'taskset', '-c', '2,3', 'timeout', '3600', 'lake', 'build', mod],
                       cwd=L, env=env, capture_output=True, text=True)
    tm = [l for l in p.stdout.splitlines() if l.startswith('TIMEMEM')]
    err = [l for l in p.stdout.splitlines() if 'error' in l][:5]
    rec = dict(module=mod, ok=p.returncode == 0, timemem=tm[-1] if tm else None, errors=err)
    c = os.path.join(L, '.lake', 'build', 'ir', 'Erdos811', 'Cert', 'ClassAQR', 'R%d.c' % r)
    if p.returncode == 0 and os.path.exists(c):
        rec['c_bytes'] = os.path.getsize(c)
        open(c, 'w').close()
    ol = os.path.join(L, '.lake', 'build', 'lib', 'lean', 'Erdos811', 'Cert', 'ClassAQR', 'R%d.olean' % r)
    if os.path.exists(ol):
        rec['olean_bytes'] = os.path.getsize(ol)
    log.write(json.dumps(rec) + '\n'); log.flush()
    print(json.dumps(rec), flush=True)
