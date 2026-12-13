// Annealing attack on the chain lemma: look for an all-singles cyclic stack whose best
// glue-only chain from the top is worth at most 11 published units.
// Objective: best chain value (capped at CAP), ties broken by the number of chain leaves >= 12.
// Usage: chainattack n iters seed [CAP]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
static int n, CAP = 30;
static uint64_t rng;
static uint64_t xr(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }
static inline int adjv(int a, int b) { int d = a - b; if (d < 0) d += n; return d == 1 || d == n - 1; }
static inline void flip(int *p, int k) { for (int i = 0, j = k - 1; i < j; i++, j--) { int t = p[i]; p[i] = p[j]; p[j] = t; } }
static int runend(const int *p, int i) { int j = i; while (j + 1 < n && adjv(p[j], p[j + 1])) j++; return j; }
static int best; static long nodes, good;
static void chain(int *p, int acc) {
    nodes++;
    if (acc > best) best = acc;
    if (acc >= 12) { good++; }
    if (best >= CAP || nodes > 200000) return;
    int top = p[0]; int te = runend(p, 0); int topsingle = (te == 0);
    if (te == n - 1) { best = CAP; return; }
    for (int s = 0; s < 2; s++) {
        int w = s ? (top + n - 1) % n : (top + 1) % n; int q = -1;
        for (int i = te + 1; i < n; i++) if (p[i] == w) { q = i; break; }
        if (q < 0) continue;
        if (adjv(p[q - 1], p[q])) continue;
        int wsingle = !(q + 1 < n && adjv(p[q], p[q + 1]));
        int gain = topsingle && wsingle ? 1 : (topsingle || wsingle ? 7 : 13);
        flip(p, q); chain(p, acc + gain); flip(p, q);
        if (best >= CAP) return;
    }
}
static int singles(const int *p) { for (int i = 0; i + 1 < n; i++) if (adjv(p[i], p[i + 1])) return 0; return 1; }
static double eval(const int *p) { int q[256]; memcpy(q, p, sizeof(int) * n); best = 0; nodes = 0; good = 0; chain(q, 0); return best + 0.001 * log(1.0 + good); }
int main(int argc, char **argv) {
    n = atoi(argv[1]); long iters = atol(argv[2]); rng = 88172645463325252ULL ^ (uint64_t)atol(argv[3]) * 0x9E3779B97F4A7C15ULL;
    if (argc > 4) CAP = atoi(argv[4]);
    int p[256];
    do { for (int i = 0; i < n; i++) p[i] = i; for (int i = n - 1; i > 0; i--) { int j = xr() % (i + 1); int t = p[i]; p[i] = p[j]; p[j] = t; } } while (!singles(p));
    double cur = eval(p), bestv = cur; int bp[256]; memcpy(bp, p, sizeof(int) * n);
    for (long it = 0; it < iters; it++) {
        double T = 1.5 * (1.0 - (double)it / iters) + 0.05;
        int q[256]; memcpy(q, p, sizeof(int) * n);
        int kind = xr() % 3;
        if (kind == 0) { int a = xr() % n, b = xr() % n; int t = q[a]; q[a] = q[b]; q[b] = t; }
        else if (kind == 1) { int a = xr() % n, b = xr() % n; if (a > b) { int t = a; a = b; b = t; } for (int i = a, j = b; i < j; i++, j--) { int t = q[i]; q[i] = q[j]; q[j] = t; } }
        else { int a = xr() % n, b = xr() % n; int v = q[a]; if (a < b) memmove(q + a, q + a + 1, sizeof(int) * (b - a)); else memmove(q + b + 1, q + b, sizeof(int) * (a - b)); q[b] = v; }
        if (!singles(q)) continue;
        double e = eval(q);
        if (e <= cur || (double)(xr() % 1000000) / 1e6 < exp((cur - e) / T)) { memcpy(p, q, sizeof(int) * n); cur = e; if (e < bestv) { bestv = e; memcpy(bp, p, sizeof(int) * n); } }
    }
    printf("n=%d best chain value found (min over stacks) = %.3f :", n, bestv); for (int i = 0; i < n; i++) printf(" %d", bp[i]); printf("\n");
    return 0;
}
