// "Some restart point pays": for every all-singles cyclic stack of n pancakes (top value 0), the number
// of restart points (positions 1..n-1, the flip must not glue) whose best glue-only chain is worth >= 12
// published units.  Reports the minimum of that count and of the best value over restart points.
// Usage: anyrestart n [second]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int n, second = -1;
static inline int adjv(int a, int b) { int d = a - b; if (d < 0) d += n; return d == 1 || d == n - 1; }
static inline void flip(int *p, int k) { for (int i = 0, j = k - 1; i < j; i++, j--) { int t = p[i]; p[i] = p[j]; p[j] = t; } }
static int runend(const int *p, int i) { int j = i; while (j + 1 < n && adjv(p[j], p[j + 1])) j++; return j; }
static int best;
static void chain(int *p, int acc) {
    if (acc > best) best = acc;
    if (best >= 12) return;
    int top = p[0]; int te = runend(p, 0); int topsingle = (te == 0);
    if (te == n - 1) { best = 99; return; }
    for (int s = 0; s < 2; s++) {
        int w = s ? (top + n - 1) % n : (top + 1) % n; int q = -1;
        for (int i = te + 1; i < n; i++) if (p[i] == w) { q = i; break; }
        if (q < 0) continue;
        if (adjv(p[q - 1], p[q])) continue;
        int wsingle = !(q + 1 < n && adjv(p[q], p[q + 1]));
        int gain = topsingle && wsingle ? 1 : (topsingle || wsingle ? 7 : 13);
        flip(p, q); chain(p, acc + gain); flip(p, q);
        if (best >= 12) return;
    }
}
static long total, hist[64]; static int mincount = 1 << 30, worst[32];
static int p[32], used[32];
static void gen(int k) {
    if (k == n) {
        int q[32], good = 0, tried = 0;
        for (int i = 1; i < n; i++) {
            memcpy(q, p, sizeof(int) * n);
            if (i + 1 < n && adjv(q[0], q[i + 1])) continue;   // restart that glues: skip (it is even better)
            flip(q, i + 1); tried++; best = 0; chain(q, 0); if (best >= 12) good++;
        }
        int bad = tried - good; hist[bad > 60 ? 60 : bad]++; total++;
        if (good < mincount) { mincount = good; memcpy(worst, p, sizeof(int) * n); }
        return;
    }
    for (int v = 1; v < n; v++) if (!used[v] && !adjv(p[k - 1], v) && (k != 1 || second < 0 || v == second)) { used[v] = 1; p[k] = v; gen(k + 1); used[v] = 0; }
}
int main(int argc, char **argv) {
    n = atoi(argv[1]); if (argc > 2) second = atoi(argv[2]);
    p[0] = 0; used[0] = 1; gen(1);
    printf("n=%d stacks=%ld fewest paying restart points=%d at:", n, total, mincount); for (int i = 0; i < n; i++) printf(" %d", worst[i]); printf("\n  bad restart points per stack:");
    for (int i = 0; i <= 60; i++) if (hist[i]) printf(" %d:%ld", i, hist[i]); printf("\n");
    return 0;
}
