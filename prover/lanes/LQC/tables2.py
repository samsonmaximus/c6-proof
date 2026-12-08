# tables2.py (L-QC): extra tables from final_status.npy (written by final_count.py): by number of cells and forcing flag.
import numpy as np, collections, lookup, vc
M, idx, sh, fo = lookup.load(); F = np.load('final_status.npy'); cells = np.array([bin(int(x)).count('1') for x in M]); V = vc.vc_all(M)
print('cells | forcing: classes / Certified killed / FEASIBLE / UNKNOWN / open | non-forcing: the same')
for c in range(11, 37):
    row = []
    for f in (True, False):
        m = (cells == c) & (fo == f); row.append('%6d / %6d / %3d / %d / %5d' % (m.sum(), (F[m] == 1).sum(), (F[m] == -1).sum(), (F[m] == -2).sum(), (F[m] == 0).sum()))
    if ((cells == c)).sum(): print(' %2d | %s | %s' % (c, row[0], row[1]))
print('open classes by vertex cover number and forcing:', sorted(collections.Counter((int(V[i]), bool(fo[i])) for i in np.nonzero(F == 0)[0]).items()))
m = fo & (cells >= 19); print('forcing classes with at least 19 cells:', int(m.sum()), 'Certified killed', int((F[m] == 1).sum()), 'FEASIBLE', int((F[m] == -1).sum()), 'open', int((F[m] == 0).sum()))
m = cells >= 25; print('classes with at least 25 cells:', int(m.sum()), 'Certified killed', int((F[m] == 1).sum()), 'FEASIBLE', int((F[m] == -1).sum()), 'open', int((F[m] == 0).sum()))
