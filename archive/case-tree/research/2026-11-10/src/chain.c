// Chain-lookahead sorter (polynomial time for fixed depth D).
// Rule: a "glue" is a flip that creates an adjacency without cutting one.
//   - If glues exist, play the glue after which the longest glue-only chain (to depth D) is longest.
//   - If none exists (stuck), play the non-cutting flip after which that chain is longest
//     (ties: the smaller flip). This is a wasted flip.
// Reads stacks (values 1..n, top first), one per line. Prints n, breakpoints b, flips used, waste.
// Usage: chain D [verbose]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXN 1024
static int n, p[MAXN + 2], D;
static inline int adj(int a, int b) { int d = a - b; return d == 1 || d == -1; }
static inline void flip(int k) { for (int i = 0, j = k - 1; i < j; i++, j--) { int t = p[i]; p[i] = p[j]; p[j] = t; } }

// longest chain of glues from the current stack, up to depth d
static int chain(int d) {
    if (d == 0) return 0;
    int best = 0, x = p[0];
    for (int k = 2; k <= n; k++) {
        if (!adj(x, p[k]) || adj(p[k - 1], p[k])) continue;
        flip(k);
        int c = 1 + chain(d - 1);
        flip(k);
        if (c > best) best = c;
        if (best == d) break;
    }
    return best;
}
static int breakpoints(void) { int b = 0; for (int i = 0; i < n; i++) b += !adj(p[i], p[i + 1]); return b; }

int main(int argc, char **argv) {
    D = argc > 1 ? atoi(argv[1]) : 10; int verbose = argc > 2;
    static char line[1 << 16];
    while (fgets(line, sizeof line, stdin)) {
        n = 0; char *s = line, *end;
        for (;;) { long v = strtol(s, &end, 10); if (end == s) break; p[n++] = (int)v; s = end; }
        if (!n) continue; p[n] = n + 1;
        int b0 = breakpoints(), flips = 0, waste = 0;
        while (breakpoints() > 0) {
            int x = p[0], bestk = -1, bestv = -1, isglue = 0;
            for (int k = 2; k <= n; k++) {
                if (!adj(x, p[k]) || adj(p[k - 1], p[k])) continue;
                flip(k); int v = chain(D); flip(k);
                if (v > bestv) { bestv = v; bestk = k; }
                isglue = 1;
            }
            if (!isglue) {
                for (int k = 2; k <= n; k++) {
                    if (adj(p[k - 1], p[k])) continue;      // never cut an adjacency
                    flip(k); int v = chain(D); flip(k);
                    if (v > bestv) { bestv = v; bestk = k; }
                }
                waste++;
            }
            flip(bestk); flips++;
            if (verbose) printf(" %d", bestk);
            if (flips > 4 * n + 10) { printf("LOOP\n"); break; }
        }
        if (verbose) printf("\n");
        printf("n=%d b=%d flips=%d waste=%d ratio=%.4f\n", n, b0, flips, waste, (double)flips / n);
        fflush(stdout);
    }
    return 0;
}
