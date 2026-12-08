# export_pool.py (L-QC): write the whole pool of a run (base cuts + clause log) in certificate format, for cutval.py.
#   python3 export_pool.py TAG OUT.json
import sys, os, importlib
cq = importlib.import_module(os.environ.get('ENGINE', 'cq'))
E = cq.Engine(); E.load('state_%s/pool.pkl' % sys.argv[1]); E.export(sys.argv[2], [], name='pool of run ' + sys.argv[1], expect=False); print('base cuts', len(E.recs), 'clauses', len(E.log))
