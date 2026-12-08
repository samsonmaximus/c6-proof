#!/usr/bin/env python3
"""regress.py (L-QC): the verifier must rebuild, for an already certified batch, the CNF with the md5 of record.
  ENGINE=cq|cq2|cq3 python3 regress.py TAG FIRST LAST      (re-exports the certificate of batch FIRST..LAST of run TAG, runs
  cqverify.py --nodrat on it and compares the md5 of the CNF with the record in results_cert.jsonl)"""
import sys, os, json, subprocess, importlib
cq = importlib.import_module(os.environ.get('ENGINE', 'cq'))
SC = '/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqc/'
tag, a, b = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
old = [r for r in map(json.loads, open('results_cert.jsonl')) if r.get('tag') == tag and r.get('first_cube') == a and r.get('last_cube') == b and r.get('certified')][-1]
cubes = [c for c in map(json.loads, open('cubes_%s.jsonl' % tag)) if a <= c['cube'] <= b]
E = cq.Engine(); E.load('state_%s/pool.pkl' % tag); path = SC + 'regress_%s_%d_%d.json' % (tag, a, b)
E.export(path, [(c['pos'], c['neg']) for c in cubes], nlog=old['nlog'], name='%s cubes %d..%d' % (tag, a, b))
r = subprocess.run([sys.executable, 'cqverify.py', path, SC, '--nodrat'], capture_output=True, text=True); new = json.loads(r.stdout.strip().split('\n')[-1])
print(json.dumps(dict(tag=tag, first=a, last=b, md5_of_record=old['md5'], md5_now=new['md5'], same=old['md5'] == new['md5'], header=new['header'], result=new['result'])))
os.remove(path)
