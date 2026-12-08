/* laud_cover.c (L-AUD): own cover check.  For every cube the complete list of classes it covers.
 *   ./laud_cover classes.bin cubes.txt pairs_out.bin
 * classes.bin: uint64 records, low 36 bits = canonical mask (bit 6a+b <-> cell (a,b)).
 * cubes.txt:   one cube per line "gid pos neg".
 * Rule (CPROOF 4): a class is covered iff some member of the class matches the cube, i.e. iff the canonical member S satisfies
 *   g(pos) subset S and g(neg) disjoint from S for one of the 1440 maps g: (a,b) -> (p a, p b) or (p b, p a).
 * Method (own; not the lane's loop): one bitset over the classes per cell; the classes matching one image are the AND of the
 * bitsets of the positive cells and the complements of the negative ones, done blockwise with early exit.
 * Output: uint32 pairs (class index, gid), for every (class, cube) with the class covered by the cube.
 *   gcc -O3 -march=native -o laud_cover laud_cover.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#define BLK 32
static int PERM[720][6], np_ = 0;
static void rec(int *p, unsigned used, int k) {
    if (k == 6) { memcpy(PERM[np_++], p, 6 * sizeof(int)); return; }
    for (int v = 5; v >= 0; v--) if (!(used >> v & 1)) { p[k] = v; rec(p, used | 1u << v, k + 1); }
}
static uint64_t image(uint64_t m, const int *q, int tr) {
    uint64_t o = 0;
    while (m) { int c = __builtin_ctzll(m); m &= m - 1; int a = c / 6, b = c % 6; o |= 1ull << (tr ? 6 * q[b] + q[a] : 6 * q[a] + q[b]); }
    return o;
}
typedef struct { uint64_t p, n; } img_t;
static int cmp(const void *x, const void *y) { const img_t *a = x, *b = y; if (a->p != b->p) return a->p < b->p ? -1 : 1; if (a->n != b->n) return a->n < b->n ? -1 : 1; return 0; }
int main(int argc, char **argv) {
    int p[6]; rec(p, 0, 0);
    FILE *f = fopen(argv[1], "rb"); fseek(f, 0, SEEK_END); long n = ftell(f) / 8; fseek(f, 0, SEEK_SET);
    uint64_t *A = malloc(8 * n); if (fread(A, 8, n, f) != (size_t)n) return 1; fclose(f);
    long nw = (n + 63) / 64; nw = (nw + BLK - 1) / BLK * BLK;
    uint64_t *B = calloc(36 * nw, 8), *NB = calloc(36 * nw, 8), *R = malloc(8 * nw);
    for (long i = 0; i < n; i++) { uint64_t s = A[i] & ((1ull << 36) - 1); for (int c = 0; c < 36; c++) { if (s >> c & 1) B[c * nw + i / 64] |= 1ull << (i % 64); else NB[c * nw + i / 64] |= 1ull << (i % 64); } }
    uint64_t diag = 0; for (int a = 0; a < 6; a++) diag |= 1ull << (7 * a);
    for (long i = 0; i < n; i++) if ((A[i] & diag) != diag) { fprintf(stderr, "class without full diagonal\n"); return 1; }
    FILE *c = fopen(argv[2], "r"), *out = fopen(argv[3], "wb"); unsigned long long gid, pos, neg; long ncube = 0, npairs = 0, nimg = 0;
    img_t *I = malloc(sizeof(img_t) * 1440);
    while (fscanf(c, "%llu %llu %llu", &gid, &pos, &neg) == 3) {
        ncube++;
        if (pos & neg) { fprintf(stderr, "cube %llu: pos and neg overlap\n", gid); return 1; }
        if ((pos | neg) >> 36) { fprintf(stderr, "cube %llu: bits above 36\n", gid); return 1; }
        int k = 0;
        for (int i = 0; i < 720; i++) for (int tr = 0; tr < 2; tr++) { I[k].p = image(pos, PERM[i], tr); I[k].n = image(neg, PERM[i], tr); k++; }
        qsort(I, k, sizeof(img_t), cmp); int k2 = 0; for (int j = 0; j < k; j++) if (!k2 || cmp(&I[j], &I[k2 - 1])) I[k2++] = I[j];
        memset(R, 0, 8 * nw); nimg += k2;
        for (int j = 0; j < k2; j++) {
            const uint64_t *lit[36]; int nl = 0;
            for (int cc = 35; cc >= 0; cc--) { if (I[j].p >> cc & 1) lit[nl++] = B + cc * nw; else if (I[j].n >> cc & 1) lit[nl++] = NB + cc * nw; }
            for (long w0 = 0; w0 < nw; w0 += BLK) {
                uint64_t acc[BLK]; for (int w = 0; w < BLK; w++) acc[w] = ~0ull;
                int alive = 1;
                for (int l = 0; l < nl && alive; l++) { const uint64_t *L = lit[l] + w0; uint64_t any = 0; for (int w = 0; w < BLK; w++) { acc[w] &= L[w]; any |= acc[w]; } alive = any != 0; }
                if (alive) for (int w = 0; w < BLK; w++) R[w0 + w] |= acc[w];
            }
        }
        for (long w = 0; w < nw; w++) { uint64_t x = R[w]; while (x) { long i = 64 * w + __builtin_ctzll(x); x &= x - 1; if (i < n) { uint32_t pr[2] = {(uint32_t)i, (uint32_t)gid}; fwrite(pr, 4, 2, out); npairs++; } } }
        if (ncube % 500 == 0) { fprintf(stderr, "cubes %ld pairs %ld\n", ncube, npairs); fflush(stderr); }
    }
    fclose(out);
    printf("classes %ld cubes %ld distinct images %ld pairs %ld\n", n, ncube, nimg, npairs);
    return 0;
}
