/* lratz.c: lratz IN.lrat OUT.lratz
   Re-encodes a (renumbered) text LRAT proof into the printable format that
   Erdos811.LratZ.decodeLratZ (lean/Erdos811/LratZ.lean) expands back to LRAT text.
   Untrusted: the Lean checker checks the decoded proof.
   Per line: zz(id - previous id); then for an addition: nlits+1, zz(lit)..., nhints, zz(id - hint)...;
   for a deletion: 0, nids, zz(x_1 - id), zz(x_2 - x_1), ....  Numbers are base 47, least significant digit first,
   digits continued by the bytes 79..125 and ended by a byte 32..78. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static FILE *out;
static void enc(unsigned long long n) {
  while (n >= 47) { fputc(79 + (int)(n % 47), out); n /= 47; }
  fputc(32 + (int)n, out);
}
static unsigned long long zz(long long v) { return v >= 0 ? 2ULL * v : 2ULL * (unsigned long long)(-v) - 1; }
int main(int argc, char **argv) {
  if (argc != 3) { fprintf(stderr, "usage: lratz IN OUT\n"); return 2; }
  FILE *in = fopen(argv[1], "r"); out = fopen(argv[2], "w");
  if (!in || !out) { perror("open"); return 2; }
  static char buf[1 << 24];
  long long *a = malloc(sizeof(long long) * (1 << 22));
  long long prev = 0;
  size_t cap = 1 << 22;
  char *line = NULL; size_t lcap = 0; ssize_t len;
  while ((len = getline(&line, &lcap, in)) > 0) {
    char *p = line, *e;
    long long id = strtoll(p, &e, 10);
    if (e == p) continue;
    p = e;
    while (*p == ' ') p++;
    int del = (*p == 'd');
    if (del) p++;
    size_t n = 0;
    for (;;) {
      long long v = strtoll(p, &e, 10);
      if (e == p) break;
      if (n == cap) { cap *= 2; a = realloc(a, sizeof(long long) * cap); }
      a[n++] = v; p = e;
    }
    enc(zz(id - prev)); prev = id;
    if (del) {
      /* ids ... 0 */
      size_t k = n - 1;
      enc(0); enc(k);
      long long q = id;
      for (size_t i = 0; i < k; i++) { enc(zz(a[i] - q)); q = a[i]; }
    } else {
      size_t z = 0; while (a[z] != 0) z++;
      enc(z + 1);
      for (size_t i = 0; i < z; i++) enc(zz(a[i]));
      size_t k = n - z - 2;
      enc(k);
      for (size_t i = z + 1; i < z + 1 + k; i++) enc(zz(id - a[i]));
    }
  }
  (void)buf;
  fclose(out); return 0;
}
