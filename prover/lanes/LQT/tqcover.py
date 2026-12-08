#!/usr/bin/env python3
"""tqcover.py (L-QT): bookkeeping check of a cover of a region of D-space (TPROOF.md section 3, Proposition 3.2).
   python3 tqcover.py cover.json [outdir]
cover.json: S, regions [{name, hyps, kind: 'triangle'|'plain', file}].  For every region: the bundle (tqbundle.check) or the
plain certificate (tqverify.verify; it must have no mixed rows and minagr = on) is verified and its hypotheses must be exactly
the hypotheses of the region.  The statement that the regions cover the claimed part of D-space is NOT checked here."""
import sys, os, json, gzip
import tqverify, tqbundle
def main():
    path = sys.argv[1]; C = json.load(open(path)); d = os.path.dirname(os.path.abspath(path)); out = sys.argv[2] if len(sys.argv) > 2 else d
    S = sorted(tuple(s) for s in C['S']); res = []; ok = True
    for R in C['regions']:
        f = os.path.join(d, R['file']); hy = tqbundle.norm_hyps(R['hyps'])
        if R['kind'] == 'triangle':
            B = json.load(open(f)); assert sorted(tuple(s) for s in B['S']) == S and tqbundle.norm_hyps(B['hyps']) == hy
            r = tqbundle.check(f, out); good = r['verdict'] == 'TRIANGLE CERTIFIED'
            res.append(dict(region=R['name'], kind='triangle', file=R['file'], md5=r['bundle_md5'], colours=r['colours'], weights=r['weights'], q=r['q'], instances=len(r['instances']), verdict=r['verdict']))
        else:
            J = json.load(gzip.open(f, 'rt') if f.endswith('.gz') else open(f)); assert sorted(tuple(s) for s in J['S']) == S and tqbundle.norm_hyps(J.get('hyps', [])) == hy and J['minagr'] is True and not J.get('mrows') and not J.get('ghyps')
            r = tqverify.verify(f, out); good = r['result'] == 's UNSATISFIABLE' and (r['check'] == 's VERIFIED' or r.get('empty_clause')) and r['header_ok']
            res.append(dict(region=R['name'], kind='plain', file=R['file'], md5=r['cert_md5'], nodes=r['nodes'], cuts=r['cuts'], cnf_md5=r['md5'], header=r['header'], file_clauses=r['file_clauses'], result=r['result'], check=r['check'], verdict='CERTIFIED' if good else 'NOT CERTIFIED'))
        ok &= good
    rec = dict(cover=os.path.basename(path), name=C.get('name', ''), regions=res, verdict='ALL REGIONS CERTIFIED' if ok else 'NOT ALL CERTIFIED'); print(json.dumps(rec))
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results_qt.jsonl'), 'a') as fh: fh.write(json.dumps(rec) + '\n')
if __name__ == '__main__': main()
