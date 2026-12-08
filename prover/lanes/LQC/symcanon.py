# symcanon.py (L-QC): canonical representative (minimum 36-bit image under the group of order 1440) of a support.
def canon(G, S): return min(G.img_mask(g, S) for g in range(1440))
