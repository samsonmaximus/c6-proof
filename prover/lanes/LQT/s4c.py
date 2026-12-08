# s4c.py: helpers for the 4-leaf star with centre.  D from (n1,n2,n3,n4; tot): D(0,l)=D(l,0)=n_l, D(l,l)=tot-n_l, D(0,0)=tot-sum, D(5,5)=tot
import dq
S4C = dq.star_S((1, 2, 3, 4), True)
ROWS = '11111./11..../1.1.../1..1../1...1./.....1'
assert dq.parse_S(ROWS) == S4C
def Dof(n, tot):
    D = {(0, 0): tot - sum(n), (5, 5): tot}
    for l, x in zip((1, 2, 3, 4), n): D[(0, l)] = D[(l, 0)] = x; D[(l, l)] = tot - x
    assert all(v > 0 for v in D.values()); return D
def Dstr(n, tot): return ','.join('%d%d=%d' % (a, b, v) for (a, b), v in sorted(Dof(n, tot).items()))
if __name__ == '__main__':
    import sys; print(Dstr(tuple(map(int, sys.argv[1].split(','))), int(sys.argv[2])))
