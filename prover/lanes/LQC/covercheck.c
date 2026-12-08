/* covercheck.c (L-QC): independent recount of the classes of the census covered by a list of cubes.
 * Own code for the group of order 1440 (no code shared with cq.py / covlib.c).
 *   ./covercheck classb_all.bin cubes.txt [status_out.bin]        cubes.txt: one cube per line "pos neg" (36-bit decimal masks)
 * A class is covered iff some image g(cube) (g in the group) matches its canonical member:  g(pos) inside S, g(neg) disjoint from S.
 * Equivalently some member of the class matches the cube.  Output: counts by shape and forcing flag.
 *   gcc -O2 -o covercheck covercheck.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
static int P[720][6], np_ = 0;
static void gen(int *p, int k) {
    if (k == 6) { for (int i = 0; i < 6; i++) P[np_][i] = p[i]; np_++; return; }
    for (int i = k; i < 6; i++) { int t = p[k]; p[k] = p[i]; p[i] = t; gen(p, k + 1); t = p[k]; p[k] = p[i]; p[i] = t; }
}
static uint64_t img(uint64_t m, const int *p, int tr) {
    uint64_t o = 0;
    for (int a = 0; a < 6; a++) for (int b = 0; b < 6; b++) if (m >> (6 * a + b) & 1) o |= 1ull << (tr ? 6 * p[b] + p[a] : 6 * p[a] + p[b]);
    return o;
}
int main(int argc, char **argv) {
    int id[6] = {0, 1, 2, 3, 4, 5}; gen(id, 0);
    FILE *f = fopen(argv[1], "rb"); fseek(f, 0, SEEK_END); long n = ftell(f) / 8; fseek(f, 0, SEEK_SET);
    uint64_t *A = malloc(8 * n); if (fread(A, 8, n, f) != (size_t)n) return 1; fclose(f);
    unsigned char *cov = calloc(n, 1); FILE *c = fopen(argv[2], "r"); unsigned long long pos, neg; long ncube = 0;
    uint64_t *IP = malloc(8 * 1440), *IN = malloc(8 * 1440);
    while (fscanf(c, "%llu %llu", &pos, &neg) == 2) {
        int k = 0; ncube++;
        if (pos & neg) { fprintf(stderr, "bad cube\n"); return 1; }
        for (int i = 0; i < 720; i++) for (int tr = 0; tr < 2; tr++) {
            uint64_t p = img(pos, P[i], tr), q = img(neg, P[i], tr); int dup = 0;
            for (int j = 0; j < k; j++) if (IP[j] == p && IN[j] == q) { dup = 1; break; }
            if (!dup) { IP[k] = p; IN[k] = q; k++; }
        }
        for (long i = 0; i < n; i++) if (!cov[i]) { uint64_t s = A[i] & ((1ull << 36) - 1); for (int j = 0; j < k; j++) if ((s & IP[j]) == IP[j] && !(s & IN[j])) { cov[i] = 1; break; } }
    }
    static const char *nm[5] = {"6", "51", "42", "411", "222"}; long tot[5][2] = {{0}}, cv[5][2] = {{0}}, T = 0, Cv = 0;
    for (long i = 0; i < n; i++) { int sh = (A[i] >> 40) & 15, fo = (A[i] >> 44) & 1; tot[sh][fo]++; cv[sh][fo] += cov[i]; T++; Cv += cov[i]; }
    printf("cubes %ld classes %ld covered %ld\n", ncube, T, Cv);
    for (int sh = 0; sh < 5; sh++) for (int fo = 0; fo < 2; fo++) if (tot[sh][fo]) printf("shape %s forcing %d: classes %ld covered %ld\n", nm[sh], fo, tot[sh][fo], cv[sh][fo]);
    if (argc > 3) { FILE *o = fopen(argv[3], "wb"); fwrite(cov, 1, n, o); fclose(o); }
    return 0;
}
