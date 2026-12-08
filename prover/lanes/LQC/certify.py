#!/usr/bin/env python3
"""certify.py (L-QC): certificates of record for the cubes of a cover run.

  python3 certify.py TAG [BATCH [START STEP]] [--keepcert]

Reads state_TAG/pool.pkl (integer multipliers of the base cuts, clause log) and cubes_TAG.jsonl.  The cubes are cut into
batches of BATCH (default 200) in the order they were learnt; for batch j the certificate contains the base cuts and the
prefix of the clause log up to the largest log length recorded for a cube of the batch (every cube was refuted with a prefix
of that prefix).  Each certificate is checked by the independent verifier cqverify.py (cuts re-derived from integers, CNF
rebuilt, CaDiCaL + DRAT + drat-trim); one record per batch is appended to results_cert.jsonl.  Resumable.
"""
import sys, os, json, subprocess, pickle, hashlib
import importlib
cq = importlib.import_module(os.environ.get('ENGINE', 'cq'))      # the engine that produced the run (cq: depth 1, cq2: design RG)
SC = os.environ.get('LQC_SC', '/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqc/')
if not SC.endswith('/'): SC += '/'
tag = sys.argv[1]; args = [a for a in sys.argv[2:] if not a.startswith('--')]; B = int(args[0]) if args else 200
start = int(args[1]) if len(args) > 1 else 0; step = int(args[2]) if len(args) > 2 else 1      # batches start, start+step, ...
cubes = [json.loads(l) for l in open('cubes_%s.jsonl' % tag)]
E = cq.Engine(); E.load('state_%s/pool.pkl' % tag)
n0 = len(cubes); cubes = [c for c in cubes if c['nlog'] <= len(E.log)]      # cubes learnt after the last checkpoint of the pool cannot be certified
if len(cubes) < n0: print('dropped', n0 - len(cubes), 'cubes learnt after the last checkpoint (their classes are not marked in status.npy either)')
done = set()
if os.path.exists('results_cert.jsonl'):
    done = {(r['tag'], r['first_cube'], r['last_cube']) for r in map(json.loads, open('results_cert.jsonl')) if r.get('certified')}
for j in range(start * B, len(cubes), B * step):
    batch = cubes[j:j + B]; key = (tag, batch[0]['cube'], batch[-1]['cube'])
    if key in done: continue
    nlog = max(c['nlog'] for c in batch)
    if nlog > len(E.log): print('batch', key, 'needs log', nlog, '> checkpointed log', len(E.log), '- stop'); break
    path = SC + 'cert_%s_%d_%d.json' % (tag, batch[0]['cube'], batch[-1]['cube'])
    E.export(path, [(c['pos'], c['neg']) for c in batch], nlog=nlog, name='%s cubes %d..%d' % key)
    r = subprocess.run([sys.executable, 'cqverify.py', path, SC], capture_output=True, text=True)
    try: rec = json.loads(r.stdout.strip().split('\n')[-1])
    except Exception: rec = dict(error=(r.stdout + r.stderr)[-500:], certified=False)
    rec.update(tag=tag, first_cube=batch[0]['cube'], last_cube=batch[-1]['cube'], nlog=nlog, cert_md5=hashlib.md5(open(path, 'rb').read()).hexdigest(), cert_bytes=os.path.getsize(path))
    open('results_cert.jsonl', 'a').write(json.dumps(rec) + '\n'); print(json.dumps(rec), flush=True)
    if '--keepcert' not in sys.argv: os.remove(path)
