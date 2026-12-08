"""laud_sym.py (L-AUD): own symmetry code.  Cells (a,b) <-> bit 6a+b.  Group: (a,b) -> (p a, p b) or (p b, p a), order 1440."""
import itertools
PERMS = list(itertools.permutations(range(6)))
DIAG = sum(1 << (7 * a) for a in range(6))
def cells_to_mask(cells):
    m = 0
    for a, b in cells: m |= 1 << (6 * a + b)
    return m
def mask_to_cells(m): return [(c // 6, c % 6) for c in range(36) if m >> c & 1]
def rows(m): return '/'.join(''.join('1' if m >> (6 * a + b) & 1 else '.' for b in range(6)) for a in range(6))
def rows_to_mask(s):
    m = 0
    for a, r in enumerate(s.split('/')):
        assert len(r) == 6
        for b, ch in enumerate(r):
            if ch == '1': m |= 1 << (6 * a + b)
            else: assert ch == '.'
    return m
def image(m, p, tr):
    o = 0
    for c in range(36):
        if m >> c & 1:
            a, b = c // 6, c % 6
            o |= 1 << (6 * p[b] + p[a] if tr else 6 * p[a] + p[b])
    return o
_cache = {}
def canon(m):
    """minimum of the 1440 images, as a 36-bit number"""
    if m in _cache: return _cache[m]
    cl = mask_to_cells(m); best = None
    for p in PERMS:
        o = 0; t = 0
        for a, b in cl: o |= 1 << (6 * p[a] + p[b]); t |= 1 << (6 * p[b] + p[a])
        if best is None or o < best: best = o
        if t < best: best = t
    _cache[m] = best
    return best
