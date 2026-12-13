// Closed-tile trap search. A tile = m consecutive values 0..m-1 sitting on top of an unknown stack.
// From its top, runs of immediate glues are explored; gluing to a value outside the tile (-1 or m) counts
// as an escape (the chain leaves the tile). A tile is a TRAP if no chain escapes and every chain has
// published slack <= 11 (SS +1, SB +7, BB +13).  Usage: tiletrap m
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int m;
static inline int adj(int a, int b) { int d = a - b; return d == 1 || d == -1; }
static inline void flip(int *p, int k) { for (int i = 0, j = k - 1; i < j; i++, j--) { int t = p[i]; p[i] = p[j]; p[j] = t; } }
static int runend(const int *p, int i) { int j = i; if (i + 1 < m && adj(p[i], p[i + 1])) { int d = p[i + 1] - p[i]; j = i + 1; while (j + 1 < m && p[j + 1] - p[j] == d) j++; } return j; }
static int runstart(const int *p, int i) { int j = i; if (i > 0 && adj(p[i], p[i - 1])) { int d = p[i - 1] - p[i]; j = i - 1; while (j > 0 && p[j - 1] - p[j] == d) j--; } return j; }
static int best, escaped;
static void chain(int *p, int acc) {
    if (acc > best) best = acc;
    if (escaped) return;
    int top = p[0]; int te = runend(p, 0); int topsingle = (te == 0);
    for (int s = 0; s < 2 && !escaped; s++) {
        int w = s ? top - 1 : top + 1;
        if (w < 0 || w >= m) { escaped = 1; return; }       // neighbour lives outside the tile
        int q = -1; for (int i = te + 1; i < m; i++) if (p[i] == w) { q = i; break; }
        if (q < 0 || runstart(p, q) != q) continue;
        int wsingle = (runend(p, q) == q);
        int gain = topsingle && wsingle ? 1 : (topsingle || wsingle ? 7 : 13);
        flip(p, q); chain(p, acc + gain); flip(p, q);
    }
}
int main(int argc, char **argv) {
    m = atoi(argv[1]); int p[16]; for (int i = 0; i < m; i++) p[i] = i;
    long total = 0, traps = 0, noesc = 0; int hist[64] = {0}; int shown = 0;
    for (;;) {
        int ok = 1; for (int i = 0; i + 1 < m; i++) if (adj(p[i], p[i + 1])) { ok = 0; break; }
        if (ok) { total++; int q[16]; memcpy(q, p, sizeof q); best = 0; escaped = 0; chain(q, 0);
            if (!escaped) { noesc++; if (best < 64) hist[best]++; if (best <= 11) { traps++; if (shown < 6) { shown++; printf("  trap (best slack %d):", best); for (int i = 0; i < m; i++) printf(" %d", p[i]); printf("\n"); } } } }
        int i = m - 2; while (i >= 0 && p[i] > p[i + 1]) i--; if (i < 0) break;
        int j = m - 1; while (p[j] < p[i]) j--; int t = p[i]; p[i] = p[j]; p[j] = t;
        for (int a = i + 1, b = m - 1; a < b; a++, b--) { t = p[a]; p[a] = p[b]; p[b] = t; }
    }
    printf("m=%d adjacency-free tiles=%ld  never escaping=%ld  traps (no escape, slack<=11)=%ld\n", m, total, noesc, traps);
    printf("  slack histogram of non-escaping tiles:"); for (int s = 0; s < 40; s++) if (hist[s]) printf(" %d:%d", s, hist[s]); printf("\n");
    return 0;
}
