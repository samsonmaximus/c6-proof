#!/usr/bin/env python3
"""ns_depth.py: for certificate files, the kind of mixed rows and the coverage depth (lead's NOTE6: words of the parent node + size of the row group - 1; a row group has more than one node only when
 several coverage nodes on one common row feed a join node).  For certificates without join nodes the depth of a node is the number of words of its parent node.
   python3 ns_depth.py cert.json ...   -> one line each: nodes, joins, max depth, mixed rows with / without D-part."""
import sys, json, os
for f in sys.argv[1:]:
    J = json.load(open(f)); N = {n['id']: n for n in J['nodes']}; joins = [n['id'] for n in J['nodes'] if len(n['parents']) > 1]
    dep = max([len(N[n['parents'][0]]['words']) for n in J['nodes'] if len(n['parents']) == 1] or [0]); mr = J.get('mrows', [])
    print(json.dumps(dict(cert=os.path.basename(f), nodes=len(N), joins=len(joins), depth=(dep if not joins else None), mrows=len(mr), mrows_with_D_part=sum(1 for m in mr if m['dco']), zero_rows=sum(1 for m in mr if not m['dco'] and all(c == -1 for t, c in m['tco'])))))
