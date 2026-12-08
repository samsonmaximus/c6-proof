// r45_enum.c (REF_45, part B): exhaustion of forcing class (a) by direct enumeration, no SAT solver.
//   r45_enum af_cubes.txt 33|6 [selftest]
// Enumerates EVERY support S containing the base permutation P33 = (0 1 2)(3 4 5) (cells (x, p(x))) or P6 = (0 1 2 3 4 5):
// 2^30 supports each.  For each S: A (a diagonal cell missing), TS (total support), NSC (in none of the 20 masks).
// F (forcing) holds because S contains the base.  Every admissible S is tested against ALL images under the group of
// order 1440 of the 355 cubes (S matches (pos,neg) iff pos inside S and neg disjoint from S) and, if none matches,
// against all images of the 179 listed supports.  An admissible S matching nothing is a COUNTEREXAMPLE.
// Also: number of permutations of type (3,3) and (6) inside S and |Stab_G(S)|, for an orbit count:
//   #classes meeting {S >= P33} = sum |Stab(S)| / (36 n33(S));  #classes with n33 = 0 = sum over S >= P6 of |Stab(S)| / (12 n6(S)).
// Cell (x,y) = bit 6x+y.  Group element (p, sw): (x,y) -> (p x, p y), or (p y, p x) if sw.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef uint64_t u64;
static int P[720][6], PT[720], np = 0;      // PT: 1 = type (3,3), 2 = type (6), 0 = other
static u64 PM[720];
static int G[1440][36];
static u64 SCM[20];
static u64 DIAG;
static void genperm(int k, int used, int *cur) {
    if (k == 6) { memcpy(P[np++], cur, 6 * sizeof(int)); return; }
    for (int c = 0; c < 6; c++) if (!((used >> c) & 1)) { cur[k] = c; genperm(k + 1, used | (1 << c), cur); }
}
static u64 apply(u64 m, const int *g) { u64 o = 0; while (m) { int i = __builtin_ctzll(m); m &= m - 1; o |= 1ULL << g[i]; } return o; }
typedef struct { u64 pos, neg; } cube_t;
typedef struct { u64 m; int j; } lst_t;
static int cmpc(const void *a, const void *b) { const cube_t *x = a, *y = b; if (x->pos != y->pos) return x->pos < y->pos ? -1 : 1; if (x->neg != y->neg) return x->neg < y->neg ? -1 : 1; return 0; }
static int cmpl(const void *a, const void *b) { const lst_t *x = a, *y = b; if (x->m != y->m) return x->m < y->m ? -1 : 1; return 0; }
// ---- total support, definition: every cell of S on a permutation inside S (S non-empty)
static int ts_def(u64 S) { u64 u = 0; for (int i = 0; i < 720; i++) if ((S & PM[i]) == PM[i]) u |= PM[i]; return S != 0 && u == S; }
// ---- total support, fast, for S containing the permutation pi: digraph x -> x' iff (x, pi(x')) in S;
//      a cell (x, pi(x')) lies on a permutation inside S iff x = x' or x' reaches x (alternating cycle).
static int colmap[64];     // column bitset -> bitset of x' with pi(x') in it
static inline int ts_fast(u64 S) {
    int adj[6], reach[6];
    for (int a = 0; a < 6; a++) { adj[a] = colmap[(S >> (6 * a)) & 63]; reach[a] = adj[a] | (1 << a); }
    for (int k = 0; k < 6; k++) for (int i = 0; i < 6; i++) if ((reach[i] >> k) & 1) reach[i] |= reach[k];
    for (int i = 0; i < 6; i++) { int m = adj[i]; while (m) { int j = __builtin_ctz(m); m &= m - 1; if (!((reach[j] >> i) & 1)) return 0; } }
    return 1;
}
// ---- stabiliser size
static int rowS[6], sg[6], sgT[6], pp[6], nauto;
static void bt(int a, int used, int sw) {
    if (a == 6) { nauto++; return; }
    int want = sw ? sgT[a] : sg[a];
    for (int c = 0; c < 6; c++) {
        if ((used >> c) & 1) continue;
        if (sg[c] != want) continue;
        pp[a] = c; int ok = 1;
        for (int b = 0; b <= a && ok; b++) {
            int pb = pp[b]; int sab = (rowS[a] >> b) & 1, sba = (rowS[b] >> a) & 1;
            if (!sw) { if (sab != ((rowS[c] >> pb) & 1) || sba != ((rowS[pb] >> c) & 1)) ok = 0; }
            else     { if (sab != ((rowS[pb] >> c) & 1) || sba != ((rowS[c] >> pb) & 1)) ok = 0; }
        }
        if (ok) bt(a + 1, used | (1 << c), sw);
    }
}
static int stab_fast(u64 S) {
    int cd[6] = {0, 0, 0, 0, 0, 0};
    for (int a = 0; a < 6; a++) { rowS[a] = (S >> (6 * a)) & 63; for (int b = 0; b < 6; b++) cd[b] += (rowS[a] >> b) & 1; }
    for (int a = 0; a < 6; a++) { int rd = __builtin_popcount(rowS[a]); int d = (rowS[a] >> a) & 1; sg[a] = rd | (cd[a] << 3) | (d << 6); sgT[a] = cd[a] | (rd << 3) | (d << 6); }
    nauto = 0; bt(0, 0, 0); bt(0, 0, 1); return nauto;
}
static int stab_def(u64 S) { int n = 0; for (int g = 0; g < 1440; g++) if (apply(S, G[g]) == S) n++; return n; }
static u64 rng_s = 88172645463325252ULL;
static u64 rnd(void) { rng_s ^= rng_s << 13; rng_s ^= rng_s >> 7; rng_s ^= rng_s << 17; return rng_s; }
int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage\n"); return 2; }
    int cur[6]; genperm(0, 0, cur);
    for (int i = 0; i < 720; i++) {
        PM[i] = 0; for (int a = 0; a < 6; a++) PM[i] |= 1ULL << (6 * a + P[i][a]);
        int seen = 0, t[6], nt = 0;
        for (int a = 0; a < 6; a++) if (!((seen >> a) & 1)) { int l = 0, j = a; while (!((seen >> j) & 1)) { seen |= 1 << j; j = P[i][j]; l++; } t[nt++] = l; }
        PT[i] = (nt == 2 && t[0] == 3 && t[1] == 3) ? 1 : (nt == 1 ? 2 : 0);
        for (int sw = 0; sw < 2; sw++) for (int x = 0; x < 6; x++) for (int y = 0; y < 6; y++)
            G[2 * i + sw][6 * x + y] = sw ? 6 * P[i][y] + P[i][x] : 6 * P[i][x] + P[i][y];
    }
    int n33 = 0, n6 = 0; static u64 M33[40], M6[120];
    for (int i = 0; i < 720; i++) { if (PT[i] == 1) M33[n33++] = PM[i]; if (PT[i] == 2) M6[n6++] = PM[i]; }
    if (n33 != 40 || n6 != 120) { fprintf(stderr, "type count\n"); return 2; }
    DIAG = 0; for (int a = 0; a < 6; a++) DIAG |= 1ULL << (7 * a);
    { int k = 0; for (int B = 0; B < 64; B++) if (__builtin_popcount(B) == 3 && (B & 1)) {
          u64 same = 0; for (int x = 0; x < 6; x++) for (int y = 0; y < 6; y++) if (((B >> x) & 1) == ((B >> y) & 1)) same |= 1ULL << (6 * x + y);
          SCM[k++] = same; SCM[k++] = ((1ULL << 36) - 1) ^ same; }
      if (k != 20) return 2; }
    // ---- data
    FILE *f = fopen(argv[1], "r"); int nc, nr; if (!f || fscanf(f, "%d %d", &nc, &nr) != 2) return 2;
    cube_t *cb = malloc(nc * sizeof(cube_t)); u64 *R = malloc(nr * sizeof(u64));
    int only1 = (argc > 3 && !strcmp(argv[3], "L1")), nkeep = 0;      // option L1: only the cubes of level 1 (no rule of record)
    for (int i = 0; i < nc; i++) { unsigned long long a, b; int s, l; if (fscanf(f, "%llu %llu %d %d", &a, &b, &s, &l) != 4) return 2;
        if (a & b) { fprintf(stderr, "bad cube\n"); return 2; }
        if (only1 && l != 1) continue;
        cb[nkeep].pos = a; cb[nkeep].neg = b; nkeep++; }
    nc = nkeep;
    for (int i = 0; i < nr; i++) { unsigned long long a; if (fscanf(f, "%llu", &a) != 1) return 2; R[i] = a; }
    fclose(f);
    cube_t *img = malloc((size_t)nc * 1440 * sizeof(cube_t)); size_t ni = 0;
    for (int i = 0; i < nc; i++) for (int g = 0; g < 1440; g++) { img[ni].pos = apply(cb[i].pos, G[g]); img[ni].neg = apply(cb[i].neg, G[g]); ni++; }
    qsort(img, ni, sizeof(cube_t), cmpc); { size_t k = 0; for (size_t i = 0; i < ni; i++) if (i == 0 || cmpc(&img[i], &img[k - 1])) img[k++] = img[i]; ni = k; }
    lst_t *lst = malloc((size_t)nr * 1440 * sizeof(lst_t)); size_t nl = 0;
    for (int j = 0; j < nr; j++) for (int g = 0; g < 1440; g++) { lst[nl].m = apply(R[j], G[g]); lst[nl].j = j; nl++; }
    qsort(lst, nl, sizeof(lst_t), cmpl);
    { size_t k = 0; for (size_t i = 0; i < nl; i++) { if (i == 0 || lst[i].m != lst[k - 1].m) lst[k++] = lst[i]; else if (lst[i].j != lst[k - 1].j) { fprintf(stderr, "two listed supports in one orbit\n"); return 2; } } nl = k; }
    printf("cubes %d listed %d distinct_cube_images %zu distinct_listed_images %zu total_blocking %zu\n", nc, nr, ni, nl, ni + nl);
    int base = atoi(argv[2]); int W33[6] = {1, 2, 0, 4, 5, 3}, W6[6] = {1, 2, 3, 4, 5, 0}; int *W = base == 33 ? W33 : W6;
    u64 BM = 0; for (int a = 0; a < 6; a++) BM |= 1ULL << (6 * a + W[a]);
    for (int v = 0; v < 64; v++) { colmap[v] = 0; for (int x = 0; x < 6; x++) if ((v >> W[x]) & 1) colmap[v] |= 1 << x; }
    int fc[30], nf = 0; for (int c = 0; c < 36; c++) if (!((BM >> c) & 1)) fc[nf++] = c;
    static u64 depLo[32768], depHi[32768]; u64 LM = 0, HM = 0;
    for (int k = 0; k < 15; k++) { LM |= 1ULL << fc[k]; HM |= 1ULL << fc[15 + k]; }
    for (int v = 0; v < 32768; v++) { u64 a = 0, b = 0; for (int k = 0; k < 15; k++) if ((v >> k) & 1) { a |= 1ULL << fc[k]; b |= 1ULL << fc[15 + k]; } depLo[v] = a; depHi[v] = b; }
    if (argc > 3 && !strcmp(argv[3], "selftest")) {     // ---- self-test of the fast routines against the definitions
        long bad_ts = 0, bad_st = 0, nts = 0, nst = 0, big = 0;
        for (long it = 0; it < 3000000; it++) {
            u64 r = rnd() & rnd(); if (it % 3 == 0) r &= rnd(); if (it % 5 == 0) r |= rnd();
            u64 S = BM | (r & ((1ULL << 36) - 1));
            int a = ts_fast(S), b = ts_def(S); nts++; if (a != b) bad_ts++;
            if (it % 8 == 0) { int s1 = stab_fast(S), s2 = stab_def(S); nst++; if (s1 != s2) bad_st++; if (s2 > 1) big++; }
        }
        // symmetric supports: orbits-unions under random group elements, and the listed supports
        for (long it = 0; it < 200000; it++) {
            u64 S = rnd() & rnd() & rnd() & ((1ULL << 36) - 1); int g = rnd() % 1440; u64 T = S; for (int k = 0; k < 6; k++) T |= apply(T, G[g]);
            if (it % 2) { int g2 = rnd() % 1440; for (int k = 0; k < 6; k++) { T |= apply(T, G[g2]); T |= apply(T, G[g]); } }
            int s1 = stab_fast(T), s2 = stab_def(T); nst++; if (s1 != s2) bad_st++; if (s2 > 1) big++;
        }
        for (int j = 0; j < nr; j++) { int s1 = stab_fast(R[j]), s2 = stab_def(R[j]); nst++; if (s1 != s2) bad_st++; }
        printf("selftest base %d: total-support tests %ld mismatches %ld; stabiliser tests %ld (with |Stab| > 1: %ld) mismatches %ld\n", base, nts, bad_ts, nst, big, bad_st);
        return (bad_ts || bad_st) ? 1 : 0;
    }
    // images that can match a superset of the base
    cube_t *bi = malloc(ni * sizeof(cube_t)); size_t nb = 0;
    for (size_t i = 0; i < ni; i++) if (!(img[i].neg & BM)) { bi[nb].pos = img[i].pos & ~BM; bi[nb].neg = img[i].neg; nb++; }
    printf("base %d: cube images compatible with the base %zu\n", base, nb);
    static u64 histA[121][1441], histL[121][1441], histB[121][1441];
    u64 n_all = 0, n_diag = 0, n_ts = 0, n_adm = 0, n_cube = 0, n_list = 0, n_bad = 0, n_adm_x2 = 0, checks = 0;
    char *hitj = calloc(nr, 1);
    cube_t *res = malloc(nb * sizeof(cube_t)); cube_t *srt = malloc(nb * sizeof(cube_t));
    for (int hi = 0; hi < 32768; hi++) {
        u64 Shi = BM | depHi[hi]; size_t nres = 0; int allm = 0;
        for (size_t i = 0; i < nb; i++) {
            if ((bi[i].pos & HM & ~Shi) || (bi[i].neg & Shi)) continue;
            u64 rp = bi[i].pos & LM, rn = bi[i].neg & LM;
            if (!rp && !rn) { allm = 1; break; }
            res[nres].pos = rp; res[nres].neg = rn; nres++;
        }
        if (!allm) {      // order by number of residual literals (counting sort)
            size_t cnt[40]; memset(cnt, 0, sizeof(cnt));
            for (size_t i = 0; i < nres; i++) cnt[__builtin_popcountll(res[i].pos | res[i].neg) + 1]++;
            for (int k = 1; k < 40; k++) cnt[k] += cnt[k - 1];
            for (size_t i = 0; i < nres; i++) srt[cnt[__builtin_popcountll(res[i].pos | res[i].neg)]++] = res[i];
        }
        size_t last = 0;
        for (int lo = 0; lo < 32768; lo++) {
            u64 L = depLo[lo], S = Shi | L; n_all++;
            if ((S & DIAG) == DIAG) continue;
            n_diag++;
            if (!ts_fast(S)) continue;
            n_ts++;
            int sc = 0; for (int k = 0; k < 20; k++) if (!(S & ~SCM[k])) { sc = 1; break; }
            if (sc) continue;
            n_adm++;
            int c33 = 0, c6 = 0;
            for (int k = 0; k < 40; k++) c33 += ((S & M33[k]) == M33[k]);
            int key = -1;
            if (base == 33) key = c33;
            else if (c33 == 0) { for (int k = 0; k < 120; k++) c6 += ((S & M6[k]) == M6[k]); key = c6; n_adm_x2++; }
            int st = 0;
            if (key >= 0) { st = stab_fast(S); histA[key][st]++; }
            int m = allm;
            if (!m && nres) {
                if (last < nres && (L & srt[last].pos) == srt[last].pos && !(L & srt[last].neg)) m = 1;
                else for (size_t i = 0; i < nres; i++) { checks++; if ((L & srt[i].pos) == srt[i].pos && !(L & srt[i].neg)) { m = 1; last = i; break; } }
            }
            if (m) { n_cube++; continue; }
            // listed?
            size_t a = 0, b = nl; while (a < b) { size_t mid = (a + b) / 2; if (lst[mid].m < S) a = mid + 1; else b = mid; }
            if (a < nl && lst[a].m == S) { n_list++; hitj[lst[a].j] = 1; if (key >= 0) histL[key][st]++; }
            else { n_bad++; if (key >= 0) histB[key][st]++; if (n_bad <= 50 && !only1) printf("COUNTEREXAMPLE %llu\n", (unsigned long long)S); }
        }
        if ((hi & 2047) == 2047) { fprintf(stderr, "base %d hi %d adm %llu cube %llu listed %llu bad %llu checks %llu\n", base, hi + 1,
            (unsigned long long)n_adm, (unsigned long long)n_cube, (unsigned long long)n_list, (unsigned long long)n_bad, (unsigned long long)checks); }
    }
    int nh = 0; for (int j = 0; j < nr; j++) nh += hitj[j];
    printf("base %d: supports %llu  diagonal_cell_missing %llu  and_total_support %llu  admissible %llu\n", base, (unsigned long long)n_all, (unsigned long long)n_diag, (unsigned long long)n_ts, (unsigned long long)n_adm);
    printf("base %d: admissible matched_by_cube_image %llu  equal_to_listed_image %llu  COUNTEREXAMPLES %llu  listed_supports_hit %d  admissible_without_33 %llu\n", base,
           (unsigned long long)n_cube, (unsigned long long)n_list, (unsigned long long)n_bad, nh, (unsigned long long)n_adm_x2);
    printf("HITJ"); for (int j = 0; j < nr; j++) if (hitj[j]) printf(" %d", j); printf("\n");
    for (int k = 0; k < 121; k++) for (int s = 0; s < 1441; s++) { if (histA[k][s]) printf("HA %d %d %d %llu\n", base, k, s, (unsigned long long)histA[k][s]); }
    for (int k = 0; k < 121; k++) for (int s = 0; s < 1441; s++) { if (histL[k][s]) printf("HL %d %d %d %llu\n", base, k, s, (unsigned long long)histL[k][s]); }
    for (int k = 0; k < 121; k++) for (int s = 0; s < 1441; s++) { if (histB[k][s]) printf("HB %d %d %d %llu\n", base, k, s, (unsigned long long)histB[k][s]); }
    return 0;
}
