/* census.c (L-QC): exact census of class (b) of statement Q'.
 *
 * A support S of class (b) contains the six diagonal cells; its off-diagonal part is a set E of arcs a->b (a != b) on the
 * colours 0..5 (cell (a,b) of S  <->  arc a->b).   With the full diagonal:
 *   total support  <=>  every arc lies on a directed cycle  <=>  no arc joins two different strong components;
 *   sc             <=>  some 3-set B has no arc between B and its complement
 *                  <=>  (when every arc lies in a strong component) a set of components has total size 3.
 * So class (b) = digraphs whose arcs all lie inside strong components, with component sizes
 *   {6}, {5,1}, {4,2}, {4,1,1} or {2,2,2}      (all other partitions of 6 have a sub-multiset of sum 3).
 * The program does NOT use the second equivalence: it tests sc directly on the 10 splittings (and prints the shape).
 * forcing  <=>  S contains a permutation of cycle type (6) or (3,3)  <=>  E has a Hamiltonian cycle or two disjoint triangles.
 * Group: 720 simultaneous relabellings times arc reversal (= transposition of S = exchanging u and v), order 1440.
 *
 * Two independent counts:
 *   (1) orbit representatives: all 2^30 arc sets are scanned; a class (b) set is kept iff it is the minimum of its 1440 images
 *       (as a 36-bit number, bit 6a+b <-> cell (a,b), the convention of LQH/symlib.py).  Written to classb_all.bin (uint64).
 *   (2) Burnside: for each of the 1440 group elements g the class (b) sets fixed by g are counted by enumerating the unions of
 *       g-orbits of arcs; number of classes = (sum over g) / 1440.
 * Categories: shape index (0:{6} 1:{5,1} 2:{4,2} 3:{4,1,1} 4:{2,2,2}) x forcing (0/1).
 *
 *   gcc -O2 -o census census.c ;  ./census classb_all.bin
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static int arcA[30], arcB[30], arcId[6][6];
static uint32_t FORC[160]; static int nforc = 0;
static uint32_t (*TAB)[3][1024];            /* TAB[g][chunk][value] = image of 10 arcs */
static int gperm[1440][30];                 /* arc permutation of group element g */
static int ng = 0;

/* returns -1 if not class (b); else shape index 0..4 */
static inline int classify(uint32_t m) {
    unsigned adj[6], r[6]; int a, k;
    for (a = 0; a < 6; a++) adj[a] = 0;
    /* arcs are numbered in increasing 6a+b, 5 per row */
    for (a = 0; a < 6; a++) {
        unsigned bits = (m >> (5 * a)) & 31u;   /* arcs a->b for b != a in increasing b */
        unsigned lo = bits & ((1u << a) - 1), hi = bits >> a;
        adj[a] = lo | (hi << (a + 1));
    }
    for (a = 0; a < 6; a++) r[a] = adj[a];
    for (k = 0; k < 6; k++) for (a = 0; a < 6; a++) if (r[a] >> k & 1) r[a] |= r[k];
    /* every arc a->b needs b ->* a */
    for (a = 0; a < 6; a++) {
        unsigned t = adj[a];
        while (t) { int b = __builtin_ctz(t); t &= t - 1; if (!(r[b] >> a & 1)) return -1; }
    }
    /* sc test on the 10 splittings {0,x,y} | rest: no arc across */
    {
        int x, y;
        for (x = 1; x < 6; x++) for (y = x + 1; y < 6; y++) {
            unsigned B = 1u | (1u << x) | (1u << y), Bc = 63u ^ B; int ok = 1;
            for (a = 0; a < 6 && ok; a++) { if (B >> a & 1) { if (adj[a] & Bc) ok = 0; } else { if (adj[a] & B) ok = 0; } }
            if (ok) return -1;      /* sc */
        }
    }
    /* shape from component sizes (component of a = r[a] | {a}) */
    {
        int cnt[7] = {0}; unsigned seen = 0;
        for (a = 0; a < 6; a++) if (!(seen >> a & 1)) { unsigned c = r[a] | (1u << a); seen |= c; cnt[__builtin_popcount(c)]++; }
        if (cnt[6] == 1) return 0;
        if (cnt[5] == 1) return 1;
        if (cnt[4] == 1 && cnt[2] == 1) return 2;
        if (cnt[4] == 1 && cnt[1] == 2) return 3;
        if (cnt[2] == 3) return 4;
        fprintf(stderr, "unexpected non-sc shape\n"); exit(1);
    }
}
static inline int forcing(uint32_t m) { int i; for (i = 0; i < nforc; i++) if ((m & FORC[i]) == FORC[i]) return 1; return 0; }

int main(int argc, char **argv) {
    int a, b, i, g, p[6];
    for (i = 0, a = 0; a < 6; a++) for (b = 0; b < 6; b++) if (a != b) { arcA[i] = a; arcB[i] = b; arcId[a][b] = i; i++; }
    /* permutations of cycle type (6) or (3,3) */
    for (p[0] = 0; p[0] < 6; p[0]++) for (p[1] = 0; p[1] < 6; p[1]++) for (p[2] = 0; p[2] < 6; p[2]++)
    for (p[3] = 0; p[3] < 6; p[3]++) for (p[4] = 0; p[4] < 6; p[4]++) for (p[5] = 0; p[5] < 6; p[5]++) {
        unsigned used = 0; int okp = 1, len[7] = {0}; unsigned seen = 0;
        for (i = 0; i < 6; i++) { if (used >> p[i] & 1) okp = 0; used |= 1u << p[i]; }
        if (!okp) continue;
        for (i = 0; i < 6; i++) if (!(seen >> i & 1)) { int l = 0, j = i; while (!(seen >> j & 1)) { seen |= 1u << j; j = p[j]; l++; } len[l]++; }
        if (len[6] == 1 || len[3] == 2) { uint32_t m = 0; for (i = 0; i < 6; i++) m |= 1u << arcId[i][p[i]]; FORC[nforc++] = m; }
        /* group elements */
        for (int tr = 0; tr < 2; tr++) {
            for (i = 0; i < 30; i++) { int A = p[arcA[i]], B = p[arcB[i]]; gperm[ng][i] = tr ? arcId[B][A] : arcId[A][B]; }
            ng++;
        }
    }
    if (nforc != 160 || ng != 1440) { fprintf(stderr, "bad tables %d %d\n", nforc, ng); return 1; }
    TAB = malloc(sizeof(*TAB) * 1440);
    for (g = 0; g < 1440; g++) for (int ch = 0; ch < 3; ch++) for (uint32_t v = 0; v < 1024; v++) {
        uint32_t o = 0; for (i = 0; i < 10; i++) if (v >> i & 1) o |= 1u << gperm[g][10 * ch + i];
        TAB[g][ch][v] = o;
    }
    /* ---------- (1) scan of all 2^30 arc sets */
    uint64_t lab[5][2] = {{0}}, rep[5][2] = {{0}}, repcells[5][2][31]; memset(repcells, 0, sizeof repcells);
    uint64_t stabsum[5][2] = {{0}};     /* sum over representatives of 1440/|stabiliser| = orbit sizes: must equal lab */
    FILE *out = fopen(argc > 1 ? argv[1] : "classb_all.bin", "wb");
    uint64_t diag = 0; for (a = 0; a < 6; a++) diag |= 1ull << (7 * a);
    for (uint32_t m = 0; m < (1u << 30); m++) {
        int sh = classify(m); if (sh < 0) continue;
        int f = forcing(m); lab[sh][f]++;
        uint32_t c0 = m & 1023, c1 = (m >> 10) & 1023, c2 = m >> 20; int canon = 1, stab = 0;
        for (g = 0; g < 1440; g++) { uint32_t im = TAB[g][0][c0] | TAB[g][1][c1] | TAB[g][2][c2]; if (im < m) { canon = 0; break; } if (im == m) stab++; }
        if (!canon) continue;
        rep[sh][f]++; repcells[sh][f][__builtin_popcount(m)]++; stabsum[sh][f] += 1440 / stab;
        uint64_t M = diag; for (i = 0; i < 30; i++) if (m >> i & 1) M |= 1ull << (6 * arcA[i] + arcB[i]);
        uint64_t rec = M | ((uint64_t)sh << 40) | ((uint64_t)f << 44) | ((uint64_t)stab << 48);
        fwrite(&rec, 8, 1, out);
    }
    fclose(out);
    /* ---------- (2) Burnside */
    uint64_t fix[5][2] = {{0}};
    for (g = 0; g < 1440; g++) {
        uint32_t orb[30]; int no = 0; unsigned long seen = 0;
        for (i = 0; i < 30; i++) if (!(seen >> i & 1)) { uint32_t o = 0; int j = i; while (!(seen >> j & 1)) { seen |= 1ul << j; o |= 1u << j; j = gperm[g][j]; } orb[no++] = o; }
        if (no == 30) { for (int sh = 0; sh < 5; sh++) for (int f = 0; f < 2; f++) fix[sh][f] += lab[sh][f]; continue; }   /* identity */
        /* Gray-code enumeration of the unions of orbits */
        uint32_t m = 0;
        for (uint64_t k = 0; k < (1ull << no); k++) {
            if (k) { int bit = __builtin_ctzll(k); m ^= orb[bit]; }
            int sh = classify(m); if (sh >= 0) fix[sh][forcing(m)]++;
        }
    }
    static const char *nm[5] = {"6", "51", "42", "411", "222"};
    uint64_t T[2] = {0, 0}, TB[2] = {0, 0};
    printf("shape forcing labelled orbit_reps burnside_sum burnside_orbits orbit_size_sum_check\n");
    for (int sh = 0; sh < 5; sh++) for (int f = 0; f < 2; f++) {
        printf("%s %d %llu %llu %llu %llu%s %s\n", nm[sh], f, (unsigned long long)lab[sh][f], (unsigned long long)rep[sh][f], (unsigned long long)fix[sh][f],
               (unsigned long long)(fix[sh][f] / 1440), fix[sh][f] % 1440 ? " (NOT DIVISIBLE)" : "", stabsum[sh][f] == lab[sh][f] ? "ok" : "MISMATCH");
        T[f] += rep[sh][f]; TB[f] += fix[sh][f] / 1440;
    }
    printf("total non-forcing: reps %llu burnside %llu\n", (unsigned long long)T[0], (unsigned long long)TB[0]);
    printf("total forcing:     reps %llu burnside %llu\n", (unsigned long long)T[1], (unsigned long long)TB[1]);
    printf("total class (b):   reps %llu burnside %llu\n", (unsigned long long)(T[0] + T[1]), (unsigned long long)(TB[0] + TB[1]));
    printf("cells(with diagonal) histogram of representatives: shape forcing: count per number of cells 6..36\n");
    for (int sh = 0; sh < 5; sh++) for (int f = 0; f < 2; f++) { printf("%s %d:", nm[sh], f); for (i = 0; i <= 30; i++) printf(" %llu", (unsigned long long)repcells[sh][f][i]); printf("\n"); }
    return 0;
}
