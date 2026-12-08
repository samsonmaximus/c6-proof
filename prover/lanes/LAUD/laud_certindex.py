#!/usr/bin/env python3
"""laud_certindex.py (L-AUD): reads the field S of every certificate file of the lanes and maps it to a class.
   python3 laud_certindex.py CLASSES.bin OUT.json
For every *.json / *.json.gz under the certificate directories: S (list of cells), its mask, the canonical mask (own code),
the class index if the canonical mask is in the class list, md5 of the uncompressed content, and a few header fields."""
import sys, os, json, gzip, hashlib, struct, glob
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import laud_sym as sym
LANES = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
DIRS = ['LQD/certs', 'LQR/certs', 'LQT/certs', 'LQT/certs_sf', 'LEAD_PM/aw_sweep/certs', 'REF_36/certs', 'REF_37/certs']
raw = open(sys.argv[1], 'rb').read(); M = [x & ((1 << 36) - 1) for x in struct.unpack('<%dQ' % (len(raw) // 8), raw)]; idx = {m: i for i, m in enumerate(M)}
out = {}
for d in DIRS:
    for p in sorted(glob.glob(os.path.join(LANES, d, '*.json')) + glob.glob(os.path.join(LANES, d, '*.json.gz'))):
        key = d + '/' + os.path.basename(p)
        try:
            data = gzip.open(p, 'rb').read() if p.endswith('.gz') else open(p, 'rb').read()
            j = json.loads(data)
        except Exception as e:
            out[key] = dict(error=str(e)[:100]); continue
        r = dict(md5=hashlib.md5(data).hexdigest(), bytes=len(data), mtime=int(os.path.getmtime(p)))
        if isinstance(j, dict) and 'S' in j and isinstance(j['S'], list):
            try:
                m = sym.cells_to_mask(j['S']); c = sym.canon(m)
                r.update(S_mask=m, canon=c, cls=idx.get(c), S_is_canonical=(m == c), cells=len(j['S']), S_dupes=(len(j['S']) != bin(m).count('1')))
            except Exception as e: r.update(S_error=str(e)[:100])
        else: r.update(noS=True, keys=(sorted(j.keys())[:12] if isinstance(j, dict) else 'list'))
        if isinstance(j, dict):
            for k in ('name', 'minagr'):
                if k in j: r[k] = j[k]
            for k in ('hyps', 'ghyps', 'gcl', 'nodes', 'cuts', 'mrows', 'auts'):
                if k in j and isinstance(j[k], list): r['n_' + k] = len(j[k])
            if 'hyps' in j: r['hyps'] = j['hyps'] if len(json.dumps(j['hyps'])) < 600 else 'long'
            if 'ghyps' in j and j['ghyps']: r['ghyps'] = j['ghyps'] if len(json.dumps(j['ghyps'])) < 600 else 'long'
            kinds = set()
            for nd in j.get('nodes', []) if isinstance(j.get('nodes'), list) else []:
                if isinstance(nd, dict):
                    for k in nd:
                        if k not in ('id', 'words', 'parents', 'req', 'trig', 'new'): kinds.add(k)
                    if nd.get('kind'): kinds.add('kind=' + str(nd['kind']))
            if kinds: r['node_extra_keys'] = sorted(kinds)
        out[key] = r
json.dump(out, open(sys.argv[2], 'w'))
print('files', len(out), 'with S', sum(1 for r in out.values() if 'canon' in r), 'S in class list', sum(1 for r in out.values() if r.get('cls') is not None), 'errors', sum(1 for r in out.values() if 'error' in r))
