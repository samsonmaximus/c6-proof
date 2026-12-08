# mkcover.py NAME bundle1 bundle2 ...: write certs/NAME.cover.json listing triangle bundles (region hyps copied from each bundle)
import sys, json, os
name = sys.argv[1]; regs = []; S = None
for b in sys.argv[2:]:
    B = json.load(open(os.path.join('certs', b))); S = S or B['S']; assert B['S'] == S
    regs.append(dict(name=B['name'], hyps=B['hyps'], kind='triangle', file=b, statement=B.get('statement', '')))
json.dump(dict(name=name, S=S, regions=regs), open(os.path.join('certs', name + '.cover.json'), 'w')); print(len(regs), 'regions')
