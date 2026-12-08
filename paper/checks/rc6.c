/* rc6.c -- small, self-contained tools for balanced 6-colourings of K_n.
 *
 * Companion code for the paper "Every balanced 6-colouring of a large complete graph
 * contains a rainbow hexagon".  None of this is used in the proof; it lets a reader test
 * the statements on examples.  Build:  cc -O2 -o rc6 rc6.c -lm
 *
 *   rc6 count  < colouring.txt     number of rainbow 6-cycles, colour degrees, nearest split
 *   rc6 anneal n seed steps        start from a random Cayley colouring of Z_n (n = 6d+1),
 *                                  walk through balanced colourings by 4-cycle swaps and try
 *                                  to MINIMISE the number of rainbow 6-cycles (simulated
 *                                  annealing); prints the best colouring found.
 *   rc6 random n seed swaps        random Cayley colouring of Z_n followed by `swaps` random
 *                                  balance-preserving swaps; prints the colouring.
 *
 * Colouring file format: n, then the n x n symmetric matrix of colours 0..5 (diagonal -1).
 *
 * Counting method: for every ordered pair (x,y) and every 3-set M of colours, list the
 * rainbow paths x-a-b-y whose colour set is M.  A rainbow 6-cycle through x and its
 * antipode y is a pair of such paths with complementary colour sets and disjoint
 * interiors.  Every rainbow 6-cycle is found 12 times (6 choices of x, 2 orders of the
 * two paths), so the total is divided by 12.  Cost about n^6/60 elementary steps.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

#define MAXN 128
static int n;
static signed char col[MAXN][MAXN];
static int midx[64], mcomp[20], nm = 0;
static unsigned char *LA, *LB;           /* path interiors, per (y, mask) bucket */
static int *LN;                          /* bucket sizes */
static int cap;

static void init_masks(void) {
  for (int m = 0; m < 64; m++) midx[m] = -1;
  int ms[20];
  for (int m = 0; m < 64; m++) if (__builtin_popcount(m) == 3) { midx[m] = nm; ms[nm++] = m; }
  for (int i = 0; i < 20; i++) mcomp[i] = midx[63 ^ ms[i]];
}

static void alloc_lists(void) {
  cap = n * n;
  LA = malloc((size_t)n * 20 * cap); LB = malloc((size_t)n * 20 * cap);
  LN = malloc(sizeof(int) * n * 20);
}

static long long count_rainbow(void) {
  long long tot = 0;
  for (int x = 0; x < n; x++) {
    memset(LN, 0, sizeof(int) * n * 20);
    for (int a = 0; a < n; a++) if (a != x) {
      int c1 = col[x][a];
      for (int b = 0; b < n; b++) if (b != x && b != a) {
        int c2 = col[a][b]; if (c2 == c1) continue;
        for (int y = 0; y < n; y++) if (y != x && y != a && y != b) {
          int c3 = col[b][y]; if (c3 == c1 || c3 == c2) continue;
          int k = y * 20 + midx[(1 << c1) | (1 << c2) | (1 << c3)];
          size_t o = (size_t)k * cap + LN[k]++;
          LA[o] = (unsigned char)a; LB[o] = (unsigned char)b;
        }
      }
    }
    for (int y = 0; y < n; y++) if (y != x)
      for (int m = 0; m < 20; m++) {
        int k1 = y * 20 + m, k2 = y * 20 + mcomp[m];
        size_t o1 = (size_t)k1 * cap, o2 = (size_t)k2 * cap;
        for (int i = 0; i < LN[k1]; i++) {
          int a = LA[o1 + i], b = LB[o1 + i];
          for (int j = 0; j < LN[k2]; j++) {
            int c = LA[o2 + j], d = LB[o2 + j];
            if (a != c && a != d && b != c && b != d) tot++;
          }
        }
      }
  }
  return tot / 12;
}

/* ---------- colour degrees and the nearest split ---------- */
static void degrees(int *mn, int *mx) {
  *mn = 1 << 30; *mx = 0;
  for (int v = 0; v < n; v++) {
    int dg[6] = {0};
    for (int u = 0; u < n; u++) if (u != v) dg[(int)col[v][u]]++;
    for (int c = 0; c < 6; c++) { if (dg[c] < *mn) *mn = dg[c]; if (dg[c] > *mx) *mx = dg[c]; }
  }
}

static unsigned long long rng = 88172645463325252ULL;
static unsigned long long xr(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }
static double ur(void) { return (xr() >> 11) * (1.0 / 9007199254740992.0); }

/* bad edges of (X, A): colour in A across, or colour outside A inside a side */
static int bad_edges(const int *side, int A) {
  int z = 0;
  for (int u = 0; u < n; u++) for (int v = u + 1; v < n; v++) {
    int inA = (A >> col[u][v]) & 1, across = side[u] != side[v];
    if (inA == across) z++;
  }
  return z;
}

/* local search (move single vertices while it helps), many restarts, all 20 colour 3-sets */
static int nearest_split(int restarts, int *bestA) {
  int best = 1 << 30, side[MAXN];
  for (int A = 0; A < 64; A++) if (__builtin_popcount(A) == 3)
    for (int r = 0; r < restarts; r++) {
      for (int v = 0; v < n; v++) side[v] = xr() & 1;
      int improved = 1;
      while (improved) {
        improved = 0;
        for (int v = 0; v < n; v++) {
          int delta = 0;                       /* change in bad edges if v moves */
          for (int u = 0; u < n; u++) if (u != v) {
            int inA = (A >> col[u][v]) & 1, across = side[u] != side[v];
            delta += (inA == across) ? -1 : 1;
          }
          if (delta < 0) { side[v] ^= 1; improved = 1; }
        }
      }
      int z = bad_edges(side, A);
      if (z < best) { best = z; *bestA = A; }
    }
  return best;
}

/* ---------- balanced colourings ---------- */
/* Cayley colouring of Z_n, n = 6d+1, d even: the difference classes {k,-k}, k = 1..3d,
   are split among the six colours, d/2 classes each, uniformly at random. */
static void random_cayley(int d) {
  int k3 = 3 * d, cls[3 * MAXN];
  for (int k = 0; k < k3; k++) cls[k] = k / (d / 2);
  for (int k = k3 - 1; k > 0; k--) { int j = xr() % (k + 1), t = cls[k]; cls[k] = cls[j]; cls[j] = t; }
  for (int i = 0; i < n; i++) { col[i][i] = -1;
    for (int j = 0; j < n; j++) if (i != j) {
      int k = ((j - i) % n + n) % n; if (k > k3) k = n - k;
      col[i][j] = cls[k - 1];
    } }
}

/* a balance-preserving move: an alternating 4-cycle a-b-c-e with colours p,q,p,q becomes q,p,q,p */
static int try_swap(int *sw) {
  int a = xr() % n, b = xr() % n; if (a == b) return 0;
  int p = col[a][b], c = xr() % n; if (c == a || c == b) return 0;
  int q = col[b][c]; if (q == p) return 0;
  int e = xr() % n; if (e == a || e == b || e == c) return 0;
  if (col[c][e] != p || col[e][a] != q) return 0;
  col[a][b] = col[b][a] = q; col[b][c] = col[c][b] = p; col[c][e] = col[e][c] = q; col[e][a] = col[a][e] = p;
  sw[0] = a; sw[1] = b; sw[2] = c; sw[3] = e; return 1;
}
static void undo_swap(const int *sw) {     /* the same move applied again restores the colouring */
  int a = sw[0], b = sw[1], c = sw[2], e = sw[3];
  int q = col[a][b], p = col[b][c];
  col[a][b] = col[b][a] = p; col[b][c] = col[c][b] = q; col[c][e] = col[e][c] = p; col[e][a] = col[a][e] = q;
}

static void print_colouring(FILE *f) {
  fprintf(f, "%d\n", n);
  for (int i = 0; i < n; i++) { for (int j = 0; j < n; j++) fprintf(f, "%d ", col[i][j]); fprintf(f, "\n"); }
}

static void report(const char *tag) {
  int mn, mx, A = 0; degrees(&mn, &mx);
  long long r = count_rainbow();
  int z = nearest_split(n <= 25 ? 60 : 20, &A);
  /* number of 6-cycles in K_n: n!/((n-6)! * 12) */
  double cyc = 1; for (int i = 0; i < 6; i++) cyc *= (n - i); cyc /= 12;
  printf("%s n=%d colour-degree range [%d,%d] rainbow_C6=%lld (fraction of all 6-cycles %.5f; "
         "uniform random colouring: 0.01543) nearest_split_bad_edges<=%d\n", tag, n, mn, mx, r, r / cyc, z);
}

int main(int argc, char **argv) {
  init_masks();
  if (argc >= 2 && !strcmp(argv[1], "count")) {
    if (scanf("%d", &n) != 1 || n < 7 || n > MAXN) { fprintf(stderr, "bad n\n"); return 1; }
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) { int v; if (scanf("%d", &v) != 1) return 1; col[i][j] = v; }
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (i != j && (col[i][j] != col[j][i] || col[i][j] < 0 || col[i][j] > 5)) { fprintf(stderr, "not a 6-colouring\n"); return 1; }
    alloc_lists(); report(argc > 2 ? argv[2] : "input"); return 0;
  }
  if (argc >= 5 && (!strcmp(argv[1], "anneal") || !strcmp(argv[1], "random"))) {
    n = atoi(argv[2]); rng ^= (unsigned long long)atoll(argv[3]) * 0x9E3779B97F4A7C15ULL; long steps = atol(argv[4]);
    if (n > MAXN || (n - 1) % 12 != 0) { fprintf(stderr, "need n = 6d+1 with d even\n"); return 1; }
    for (int i = 0; i < 20; i++) xr();
    alloc_lists(); random_cayley((n - 1) / 6);
    int sw[4];
    if (!strcmp(argv[1], "random")) {
      long done = 0; while (done < steps) done += try_swap(sw);
      print_colouring(stdout); return 0;
    }
    long long cur = count_rainbow(), best = cur; static signed char bestcol[MAXN][MAXN];
    memcpy(bestcol, col, sizeof col);
    double T0 = cur * 0.002 + 1, T;
    for (long s = 0; s < steps; s++) {
      T = T0 * pow(0.001, (double)s / steps);
      while (!try_swap(sw));
      long long nw = count_rainbow();
      if (nw <= cur || ur() < exp(-(double)(nw - cur) / T)) { cur = nw; if (cur < best) { best = cur; memcpy(bestcol, col, sizeof col); } }
      else undo_swap(sw);
    }
    memcpy(col, bestcol, sizeof col);
    print_colouring(stdout); return 0;
  }
  fprintf(stderr, "usage: rc6 count [tag] < file | rc6 anneal n seed steps | rc6 random n seed swaps\n");
  return 1;
}
