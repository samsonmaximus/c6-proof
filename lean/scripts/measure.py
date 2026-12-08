#!/usr/bin/env python3
"""measure.py KIND CERT.json NAME DEPTH [OUTDIR]

Runs the whole pipeline on one certificate file and prints one JSON record with the times:
  emit (Lean prints its clause set), CaDiCaL, drat-trim -L, renumbering, and the compiled Lean
  checker (`engine check` / `engine checkcube`) with its peak resident memory.
KIND: plain (format of lanes L-QD / L-QT / L-QR, `engine emit`/`check`) or cube (format of lane
L-QC, `engine emitcube`/`checkcube`).  Nothing here is trusted; it is a measurement.
"""
import sys, os, time, json, subprocess, resource
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SOLVERS = os.environ.get('SOLVERS', os.path.join(HERE, '..', 'solvers'))
kind, cert, name, depth = sys.argv[1:5]
out = sys.argv[5] if len(sys.argv) > 5 else os.path.join(HERE, '.lake', 'm2', 'measure')
os.makedirs(out, exist_ok=True)
ENG = os.path.join(HERE, '.lake', 'build', 'bin', 'engine')
TMO = int(os.environ.get('TMO', '3000'))
cnf, drat, raw, lrat = [os.path.join(out, name + e) for e in ('.cnf', '.drat', '.raw.lrat', '.lrat')]
rec = dict(kind=kind, name=name, cert_bytes=os.path.getsize(cert))
def run(cmd, key):
    r0 = resource.getrusage(resource.RUSAGE_CHILDREN); t0 = time.time()
    try: r = subprocess.run(['nice', '-n', '10'] + cmd, capture_output=True, text=True, errors='replace', timeout=TMO)
    except subprocess.TimeoutExpired: rec[key + '_s'] = 'timeout'; return None
    r1 = resource.getrusage(resource.RUSAGE_CHILDREN)
    rec[key + '_s'] = round(time.time() - t0, 2); rec[key + '_cpu'] = round(r1.ru_utime - r0.ru_utime + r1.ru_stime - r0.ru_stime, 2)
    return r
r = run([ENG, 'emitcube' if kind == 'cube' else 'emit', cert, cnf], 'emit')
if r is None or r.returncode != 0: rec['error'] = 'emit: ' + ((r.stdout + r.stderr)[-200:] if r else 'timeout'); print(json.dumps(rec)); sys.exit(0)
rec['emit_info'] = ' | '.join(r.stdout.strip().split('\n'))[-260:]
hdr = [l for l in open(cnf) if l.startswith('p cnf')][0].split(); rec['vars'] = int(hdr[2]); rec['clauses'] = int(hdr[3]); rec['cnf_bytes'] = os.path.getsize(cnf)
r = run([os.path.join(SOLVERS, 'cadical', 'build', 'cadical'), '-q', cnf, drat], 'cadical')
rec['sat'] = ([l for l in (r.stdout if r else '').split('\n') if l.startswith('s ')] or ['?'])[0]
if rec['sat'] != 's UNSATISFIABLE': print(json.dumps(rec)); sys.exit(0)
rec['drat_bytes'] = os.path.getsize(drat)
r = run([os.path.join(SOLVERS, 'drat-trim', 'drat-trim'), cnf, drat, '-L', raw, '-t', str(TMO)], 'drattrim')
rec['drattrim'] = 'VERIFIED' if (r and 's VERIFIED' in r.stdout.replace('\r', '\n')) else 'FAILED'
if os.path.exists(raw) and os.path.getsize(raw) > 0:
    run(['python3', os.path.join(HERE, 'scripts', 'lrat_renumber.py'), str(rec['clauses']), raw, lrat], 'renumber')
else:
    run(['python3', os.path.join(HERE, 'scripts', 'lrat_trivial.py'), cnf, lrat], 'renumber'); rec['trivial'] = True
rec['lrat_bytes'] = os.path.getsize(lrat)
# the compiled Lean checker, with its peak memory (a fresh process, measured alone)
p0 = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
r = run([ENG, 'checkcube' if kind == 'cube' else 'check', cert, lrat, depth], 'check')
rec['check_out'] = (r.stdout.strip().split('\n')[-1] if r else 'timeout')
rec['maxrss_children_MB'] = round(resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / 1024)
rec['maxrss_before_check_MB'] = round(p0 / 1024)
for f in (drat, raw):
    if os.path.exists(f): os.remove(f)
if '--keep' not in sys.argv:
    for f in (cnf, lrat):
        if os.path.exists(f): os.remove(f)
print(json.dumps(rec), flush=True)
