# lqc_export.py TAG OUT.json CUBE_FIRST CUBE_LAST
# Run inside a scratch copy of lane L-QC's engine (see make_cube_cert.sh); writes only OUT.json.
# Exports, exactly as prover/lanes/LQC/certify.py does, the certificate of the cubes
# CUBE_FIRST..CUBE_LAST of the run TAG (base cuts and the prefix of the clause log), prints the md5
# of that file (to be compared with `cert_md5` in prover/lanes/LQC/results_cert.jsonl when the
# range is a batch of record), and then removes the field `expect` (the engine's own clauses,
# which the Lean checker does not read).
import sys, os, json, importlib, hashlib
cq = importlib.import_module(os.environ.get('ENGINE', 'cq'))
tag, out, a, b = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
cubes = [json.loads(l) for l in open('cubes_%s.jsonl' % tag)]
E = cq.Engine(); E.load('state_%s/pool.pkl' % tag)
batch = [c for c in cubes if a <= c['cube'] <= b]
nlog = max(c['nlog'] for c in batch); assert nlog <= len(E.log)
E.export(out, [(c['pos'], c['neg']) for c in batch], nlog=nlog, name='%s cubes %d..%d' % (tag, a, b))
print('md5 of the certificate as exported by the lane engine:', hashlib.md5(open(out, 'rb').read()).hexdigest(), os.path.getsize(out), 'bytes')
J = json.load(open(out)); J.pop('expect', None)
json.dump(J, open(out, 'w'))
print('base cuts', len(J['cuts']), 'clauses', len(J['clauses']), 'cubes', len(J['cubes']), 'design', J.get('design', 'L1'))
