/* covlib.c (L-QC): which supports of a list are matched by one of the images of a cube.
 * A cube (pos, neg) matches S iff pos is contained in S and neg is disjoint from S.   gcc -O2 -shared -fPIC -o covlib.so covlib.c */
#include <stdint.h>
int cover(const uint64_t *M, int n, const uint64_t *pos, const uint64_t *neg, int nimg, const uint8_t *skip, uint8_t *out) {
    int cnt = 0;
    for (int i = 0; i < n; i++) {
        out[i] = 0;
        if (skip && skip[i]) continue;
        uint64_t s = M[i];
        for (int j = 0; j < nimg; j++) if ((s & pos[j]) == pos[j] && (s & neg[j]) == 0) { out[i] = 1; cnt++; break; }
    }
    return cnt;
}
