// Phase-I experiment. Published units (1/11 flip): potential 18*S + 24*K, a flip costs 11.
// Repeat: search (depth D) for the best run of immediate glues from the top; if the top cannot glue,
// search over one restart flip (never cutting a run) followed by such a run. Play the best option if its
// total slack is positive; stop otherwise. Report how far this gets and the slack collected.
// Usage: phase1 n D trials seed    (random stacks)     or    phase1 0 D < stacks
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXN 400
static int n, D;
static inline int adjv(int a, int b) { int d = a - b; if (d < 0) d += n; return d == 1 || d == n - 1; }
static inline void flip(int *p, int k) { for (int i = 0, j = k - 1; i < j; i++, j--) { int t = p[i]; p[i] = p[j]; p[j] = t; } }
static int runend(const int *p, int i) { int j = i; if (i + 1 < n && adjv(p[i], p[i + 1])) { int d = p[i + 1] - p[i]; if (d < 0) d += n; j = i + 1; while (j + 1 < n) { int d2 = p[j + 1] - p[j]; if (d2 < 0) d2 += n; if (d2 == d) j++; else break; } } return j; }
static int runstart(const int *p, int i) { int j = i; if (i > 0 && adjv(p[i], p[i - 1])) { int d = p[i - 1] - p[i]; if (d < 0) d += n; j = i - 1; while (j > 0) { int d2 = p[j - 1] - p[j]; if (d2 < 0) d2 += n; if (d2 == d) j--; else break; } } return j; }
static int best, bestlen, bestpath[64], path[64];
static void chain(int *p, int depth, int acc, int len) {
    if (acc > best) { best = acc; bestlen = len; memcpy(bestpath, path, sizeof(int) * len); }
    if (depth == 0) return;
    int top = p[0]; int te = runend(p, 0); int topsingle = (te == 0);
    for (int s = 0; s < 2; s++) {
        int w = s ? (top + n - 1) % n : (top + 1) % n; int q = -1;
        for (int i = te + 1; i < n; i++) if (p[i] == w) { q = i; break; }
        if (q < 0 || runstart(p, q) != q) continue;
        int wsingle = (runend(p, q) == q);
        int gain = topsingle && wsingle ? 1 : (topsingle || wsingle ? 7 : 13);
        path[len] = q; flip(p, q); chain(p, depth - 1, acc + gain, len + 1); flip(p, q);
    }
}
static void count(const int *p, int *S, int *K) { *S = *K = 0; int i = 0; while (i < n) { int j = runend(p, i); if (j == i) (*S)++; else (*K)++; i = j + 1; } }
static uint64_t rng = 88172645463325252ULL;
static uint64_t xr(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }
static void run(int *p, int verbose) {
    int flips = 0, restarts = 0, S, K; count(p, &S, &K); int P0 = 18 * S + 24 * K;
    for (;;) {
        count(p, &S, &K); if (S + K <= 1) break;
        best = 0; bestlen = 0; chain(p, D, 0, 0);
        if (best > 0) { int take = bestlen; for (int i = 0; i < take; i++) { flip(p, bestpath[i]); flips++; } continue; }
        // stuck: one restart flip
        int rb = 0, rk = -1, rlen = 0, rpath[64];
        for (int k = 2; k <= n; k++) { if (k < n && adjv(p[k - 1], p[k])) continue; flip(p, k); best = 0; bestlen = 0; chain(p, D, 0, 0); flip(p, k);
            if (best > rb) { rb = best; rk = k; rlen = bestlen; memcpy(rpath, bestpath, sizeof(int) * bestlen); } }
        if (rb <= 11) break;
        flip(p, rk); flips++; restarts++; for (int i = 0; i < rlen; i++) { flip(p, rpath[i]); flips++; }
    }
    count(p, &S, &K); int P1 = 18 * S + 24 * K; int slack = (P0 - P1) - 11 * flips;
    printf("n=%d: stopped with S=%d K=%d after %d flips (%d restarts); slack=%d units = %.3f n flips; bound if finished by published: %.4f n\n",
           n, S, K, flips, restarts, slack, slack / 11.0 / n, (flips + (18.0 * S + 24.0 * K) / 11.0) / n);
}
int main(int argc, char **argv) {
    n = atoi(argv[1]); D = atoi(argv[2]);
    if (n == 0) { static char line[1 << 16]; while (fgets(line, sizeof line, stdin)) { int p[MAXN]; n = 0; char *s = line, *e; for (;;) { long v = strtol(s, &e, 10); if (e == s) break; p[n++] = (int)v; s = e; } if (n) { int mn = p[0]; for (int i = 0; i < n; i++) if (p[i] < mn) mn = p[i]; for (int i = 0; i < n; i++) p[i] -= mn; run(p, 0); } } return 0; }
    int trials = atoi(argv[3]); rng ^= (uint64_t)atoll(argv[4]) * 0x9E3779B97F4A7C15ULL;
    for (int t = 0; t < trials; t++) { int p[MAXN]; for (int i = 0; i < n; i++) p[i] = i; for (int i = n - 1; i > 0; i--) { int j = (int)(xr() % (uint64_t)(i + 1)); int tt = p[i]; p[i] = p[j]; p[j] = tt; } run(p, 0); }
    return 0;
}
