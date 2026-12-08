/* laud_enum.c (L-AUD): own enumeration of class (b).
 * Scans all 2^30 off-diagonal cell sets (full diagonal added), keeps a set iff its 36-bit mask (bit 6a+b <-> cell (a,b)) is the
 * minimum of its images under the 1440 maps (a,b) -> (p a, p b) or (p b, p a).  Every orbit representative is then classified
 * FROM THE DEFINITIONS (not from the cycle lemma of CPROOF 4):
 *   total support: the union of the permutation matrices contained in S equals S (720 permutations tested);
 *   sc: S lies inside one of the 20 masks BxB u BcxBc or BxBc u BcxB, |B| = 3;
 *   class (b) = full diagonal, total support, not sc;
 *   forcing: S contains a permutation of cycle type (6) or (3,3);
 *   shape: sizes of the strong components of the off-diagonal digraph (Warshall closure).
 * Output file: uint64 records  mask | shape<<40 | forcing<<44 | stab<<48   (the layout of LQC/classb_all.bin, for comparison).
 *   gcc -O2 -o laud_enum laud_enum.c ; ./laud_enum out.bin
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static int PERM[720][6]; static int np_ = 0;
static uint64_t PM[720]; static int PFORC[720];
static uint64_t (*T)[6][64];
static void rec(int *p, unsigned used, int k) {
    if (k == 6) { memcpy(PERM[np_++], p, 6 * sizeof(int)); return; }
    for (int v = 0; v < 6; v++) if (!(used >> v & 1)) { p[k] = v; rec(p, used | 1u << v, k + 1); }
}
int main(int argc, char **argv) {
    int p[6]; rec(p, 0, 0);
    if (np_ != 720) return 2;
    T = malloc(sizeof(*T) * 1440);
    for (int i = 0; i < 720; i++) {
        const int *q = PERM[i]; uint64_t m = 0; for (int a = 0; a < 6; a++) m |= 1ull << (6 * a + q[a]); PM[i] = m;
        int seen = 0, len[7] = {0}; for (int a = 0; a < 6; a++) if (!(seen >> a & 1)) { int l = 0, j = a; while (!(seen >> j & 1)) { seen |= 1 << j; j = q[j]; l++; } len[l]++; }
        PFORC[i] = (len[6] == 1 || len[3] == 2);
        for (int tr = 0; tr < 2; tr++) for (int a = 0; a < 6; a++) for (int v = 0; v < 64; v++) {
            uint64_t o = 0; for (int b = 0; b < 6; b++) if (v >> b & 1) o |= 1ull << (tr ? 6 * q[b] + q[a] : 6 * q[a] + q[b]);
            T[2 * i + tr][a][v] = o;
        }
    }
    /* the 20 sc masks */
    uint64_t SC[20]; int nsc = 0;
    for (int B = 0; B < 64; B++) if (__builtin_popcount(B) == 3 && (B & 1)) {
        uint64_t blk = 0, anti = 0;
        for (int a = 0; a < 6; a++) for (int b = 0; b < 6; b++) { if (((B >> a) & 1) == ((B >> b) & 1)) blk |= 1ull << (6 * a + b); else anti |= 1ull << (6 * a + b); }
        SC[nsc++] = blk; SC[nsc++] = anti;
    }
    if (nsc != 20) return 3;
    unsigned ROW[6][32];
    for (int a = 0; a < 6; a++) for (unsigned v = 0; v < 32; v++) { unsigned lo = v & ((1u << a) - 1), hi = v >> a; ROW[a][v] = lo | (1u << a) | (hi << (a + 1)); }
    FILE *out = fopen(argv[1], "wb");
    uint64_t nrep = 0, nb = 0, cnt[5][2] = {{0}}, lab[5][2] = {{0}}, laball = 0, ntot = 0, nsc_tot = 0, labtot_nonsc_total = 0;
    for (uint32_t m = 0; m < (1u << 30); m++) {
        unsigned r[6]; uint64_t M = 0;
        for (int a = 0; a < 6; a++) { r[a] = ROW[a][(m >> (5 * a)) & 31]; M |= (uint64_t)r[a] << (6 * a); }
        int canon = 1, stab = 0;
        for (int g = 0; g < 1440; g++) {
            uint64_t im = T[g][0][r[0]] | T[g][1][r[1]] | T[g][2][r[2]] | T[g][3][r[3]] | T[g][4][r[4]] | T[g][5][r[5]];
            if (im < M) { canon = 0; break; }
            if (im == M) stab++;
        }
        if (!canon) continue;
        nrep++; laball += 1440 / stab;
        uint64_t U = 0; int forc = 0;
        for (int i = 0; i < 720; i++) if ((PM[i] & M) == PM[i]) { U |= PM[i]; forc |= PFORC[i]; }
        int total = (U == M), sc = 0;
        for (int k = 0; k < 20; k++) if ((M & ~SC[k]) == 0) sc = 1;
        ntot += total; nsc_tot += (total && sc);
        if (!total || sc) continue;
        /* strong components of the off-diagonal digraph */
        unsigned re[6]; for (int a = 0; a < 6; a++) re[a] = r[a];
        for (int k = 0; k < 6; k++) for (int a = 0; a < 6; a++) if (re[a] >> k & 1) re[a] |= re[k];
        int sz[7] = {0}; unsigned seen = 0;
        for (int a = 0; a < 6; a++) if (!(seen >> a & 1)) { unsigned c = 0; for (int b = 0; b < 6; b++) if ((re[a] >> b & 1) && (re[b] >> a & 1)) c |= 1u << b; seen |= c; sz[__builtin_popcount(c)]++; }
        int sh = -1;
        if (sz[6] == 1) sh = 0; else if (sz[5] == 1 && sz[1] == 1) sh = 1; else if (sz[4] == 1 && sz[2] == 1) sh = 2; else if (sz[4] == 1 && sz[1] == 2) sh = 3; else if (sz[2] == 3) sh = 4;
        if (sh < 0) { fprintf(stderr, "unexpected shape for mask %llu\n", (unsigned long long)M); return 4; }
        nb++; cnt[sh][forc]++; lab[sh][forc] += 1440 / stab; labtot_nonsc_total += 1440 / stab;
        uint64_t recd = M | ((uint64_t)sh << 40) | ((uint64_t)forc << 44) | ((uint64_t)stab << 48); fwrite(&recd, 8, 1, out);
    }
    fclose(out);
    static const char *nm[5] = {"6", "51", "42", "411", "222"};
    printf("orbit representatives of all 2^30 cell sets: %llu (orbit sizes sum to %llu, 2^30 = %u)\n", (unsigned long long)nrep, (unsigned long long)laball, 1u << 30);
    printf("representatives with total support: %llu ; of these sc: %llu ; class (b): %llu (labelled %llu)\n", (unsigned long long)ntot, (unsigned long long)nsc_tot, (unsigned long long)nb, (unsigned long long)labtot_nonsc_total);
    for (int s = 0; s < 5; s++) for (int f = 0; f < 2; f++) printf("shape %s forcing %d: classes %llu labelled %llu\n", nm[s], f, (unsigned long long)cnt[s][f], (unsigned long long)lab[s][f]);
    return 0;
}
