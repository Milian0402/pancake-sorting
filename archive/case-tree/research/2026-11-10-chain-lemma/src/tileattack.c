// Attack on "some restart point always pays": anneal over gadgets g of size s; the stack is K shifted
// copies of g (values cyclic mod s*K). Objective: the number of restart points in the middle copy
// whose best glue-only chain is worth >= 12 published units (a restart that itself glues counts +12).
// A gadget with objective 0 would make every restart point bad.
// Usage: tileattack s iters seed [K]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
static int n, s, K = 7, CAP = 12;
static uint64_t rng;
static uint64_t xr(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }
static inline int adjv(int a, int b) { int d = a - b; if (d < 0) d += n; return d == 1 || d == n - 1; }
static inline void flip(int *p, int k) { for (int i = 0, j = k - 1; i < j; i++, j--) { int t = p[i]; p[i] = p[j]; p[j] = t; } }
static int runend(const int *p, int i) { int j = i; while (j + 1 < n && adjv(p[j], p[j + 1])) j++; return j; }
static int best; static long nodes;
static int pos[1024];
static void chain(int *p, int acc) {
    nodes++;
    if (acc > best) best = acc;
    if (best >= CAP || nodes > 300000) return;
    int top = p[0]; int te = runend(p, 0); int topsingle = (te == 0);
    for (int d = 0; d < 2; d++) {
        int w = d ? (top + n - 1) % n : (top + 1) % n; int q = -1;
        for (int i = te + 1; i < n; i++) if (p[i] == w) { q = i; break; }
        if (q < 0) continue;
        if (adjv(p[q - 1], p[q])) continue;
        int wsingle = !(q + 1 < n && adjv(p[q], p[q + 1]));
        int gain = topsingle && wsingle ? 1 : (topsingle || wsingle ? 7 : 13);
        flip(p, q); chain(p, acc + gain); flip(p, q);
        if (best >= CAP) return;
    }
}
static int build(const int *g, int *p) { for (int j = 0; j < K; j++) for (int i = 0; i < s; i++) p[j * s + i] = j * s + g[i]; for (int i = 0; i + 1 < n; i++) if (adjv(p[i], p[i + 1])) return 0; return 1; }
static double eval(const int *g, int *minv) {
    static int p[1024], q[1024]; if (!build(g, p)) return 1e9;
    int good = 0, sum = 0, mn = 1 << 30; int mid = (K / 2) * s;
    for (int i = mid; i < mid + s; i++) {
        memcpy(q, p, sizeof(int) * n); int bonus = adjv(q[0], q[i + 1]) ? 12 : 0; flip(q, i + 1);
        best = 0; nodes = 0; chain(q, 0); int v = best + bonus; if (v > CAP) v = CAP;
        if (v >= 12) good++; sum += v; if (v < mn) mn = v;
    }
    if (minv) *minv = mn;
    return good * 100.0 + sum;
}
int main(int argc, char **argv) {
    s = atoi(argv[1]); long iters = atol(argv[2]); rng = 88172645463325252ULL ^ (uint64_t)atol(argv[3]) * 0x9E3779B97F4A7C15ULL;
    if (argc > 4) K = atoi(argv[4]); n = s * K;
    int g[128], h[128], bg[128]; double cur;
    do { for (int i = 0; i < s; i++) g[i] = i; for (int i = s - 1; i > 0; i--) { int j = xr() % (i + 1); int t = g[i]; g[i] = g[j]; g[j] = t; } cur = eval(g, 0); } while (cur > 1e8);
    double bestv = cur; memcpy(bg, g, sizeof(int) * s);
    for (long it = 0; it < iters; it++) {
        double T = 40.0 * (1.0 - (double)it / iters) + 1.0;
        memcpy(h, g, sizeof(int) * s);
        int kind = xr() % 3, a = xr() % s, b = xr() % s;
        if (kind == 0) { int t = h[a]; h[a] = h[b]; h[b] = t; }
        else if (kind == 1) { if (a > b) { int t = a; a = b; b = t; } for (int i = a, j = b; i < j; i++, j--) { int t = h[i]; h[i] = h[j]; h[j] = t; } }
        else { int v = h[a]; if (a < b) memmove(h + a, h + a + 1, sizeof(int) * (b - a)); else memmove(h + b + 1, h + b, sizeof(int) * (a - b)); h[b] = v; }
        double e = eval(h, 0); if (e > 1e8) continue;
        if (e <= cur || (double)(xr() % 1000000) / 1e6 < exp((cur - e) / T)) { memcpy(g, h, sizeof(int) * s); cur = e; if (e < bestv) { bestv = e; memcpy(bg, g, sizeof(int) * s); } }
    }
    int mn; eval(bg, &mn);
    printf("s=%d K=%d good restart points in a period: %d of %d (objective %.0f, worst chain %d) :", s, K, (int)(bestv / 100), s, bestv, mn);
    for (int i = 0; i < s; i++) printf(" %d", bg[i] + 1); printf("\n");
    return 0;
}
