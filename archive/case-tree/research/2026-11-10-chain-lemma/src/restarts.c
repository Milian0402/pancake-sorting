// For one stack (stdin, values 0..n-1 top first, cyclic adjacency), try every restart point:
// flip the prefix ending at position i (i = 0 means no flip), then take the best glue-only chain.
// Prints the chain value per restart point and the distribution.  Usage: restarts [cap] [verbose]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int n, CAP = 40;
static inline int adjv(int a, int b) { int d = a - b; if (d < 0) d += n; return d == 1 || d == n - 1; }
static inline void flip(int *p, int k) { for (int i = 0, j = k - 1; i < j; i++, j--) { int t = p[i]; p[i] = p[j]; p[j] = t; } }
static int runend(const int *p, int i) { int j = i; while (j + 1 < n && adjv(p[j], p[j + 1])) j++; return j; }
static int best; static long nodes;
static void chain(int *p, int acc) {
    nodes++;
    if (acc > best) best = acc;
    if (best >= CAP || nodes > 5000000) return;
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
int main(int argc, char **argv) {
    if (argc > 1) CAP = atoi(argv[1]); int verbose = argc > 2;
    static int p[4096], q[4096]; n = 0; while (scanf("%d", &p[n]) == 1) n++;
    int hist[64] = {0}, mn = 1 << 30, mx = 0;
    for (int i = 0; i < n; i++) {
        memcpy(q, p, sizeof(int) * n);
        int bonus = 0;
        if (i > 0) { if (i + 1 < n && adjv(q[i], q[i + 1])) continue; /* would cut a run */ bonus = (i + 1 < n && adjv(q[0], q[i + 1])) ? 12 : 0; flip(q, i + 1); }
        best = 0; nodes = 0; chain(q, 0);
        int v = best + bonus; if (v > CAP) v = CAP;
        if (verbose) printf("restart at pos %d (value %d): %d\n", i, p[i], v);
        hist[v]++; if (v < mn) mn = v; if (v > mx) mx = v;
    }
    printf("n=%d min=%d max=%d |", n, mn, mx); for (int v = 0; v <= CAP; v++) if (hist[v]) printf(" %d:%d", v, hist[v]); printf("\n");
    return 0;
}
