// Concrete cross-check of badviews.cpp. A tile is a stack of the values 0..m-1 (no two neighbours
// consecutive) with y on top; the old top ("dirt") may sit directly above one pancake w0 (not the top,
// not y+-1): a glue onto w0 would bring the dirt back to the top, so that option is dead.
// A chain escapes if its top has a value neighbour outside the tile. Reports, per m, the least best-chain
// value over all tiles in which no chain escapes (with and without dirt).
// Usage: tiledirt m
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int m, dirtBelow;   // dirt sits directly above the pancake with value dirtBelow (-1: none)
static inline int adj(int a, int b) { int d = a - b; return d == 1 || d == -1; }
static inline void flip(int *p, int k) { for (int i = 0, j = k - 1; i < j; i++, j--) { int t = p[i]; p[i] = p[j]; p[j] = t; } }
static int best, escaped;
static void chain(int *p, int acc) {
    if (acc > best) best = acc;
    if (escaped) return;
    int top = p[0]; int te = 0; while (te + 1 < m && adj(p[te], p[te + 1])) te++;
    if (te == m - 1) { escaped = 1; return; }
    for (int s = 0; s < 2; s++) {
        int w = s ? top - 1 : top + 1;
        if (te > 0 && w == p[1]) continue;
        if (w < 0 || w >= m) { escaped = 1; return; }
        if (w == dirtBelow) continue;                             // the dirt is directly above w
        int q = -1; for (int i = te + 1; i < m; i++) if (p[i] == w) { q = i; break; }
        if (q < 0 || adj(p[q - 1], p[q])) continue;
        int wsingle = !(q + 1 < m && adj(p[q], p[q + 1]));
        int gain = (te == 0 && wsingle) ? 1 : ((te == 0 || wsingle) ? 7 : 13);
        flip(p, q); chain(p, acc + gain); flip(p, q);
        if (escaped) return;
    }
}
static int minClean = 1 << 30, minDirt = 1 << 30, wc[32], wd[32], wdb;
static int p[32], used[32];
static void gen(int k) {
    if (k == m) {
        int q[32];
        for (int d = -1; d < m; d++) {
            if (d >= 0 && (d == p[0] || adj(d, p[0]))) continue;
            // with dirt above w0 = d, the two stack neighbours of the dirt are not a block: nothing to check
            dirtBelow = d; memcpy(q, p, sizeof(int) * m); best = 0; escaped = 0; chain(q, 0);
            if (escaped) continue;
            if (d < 0) { if (best < minClean) { minClean = best; memcpy(wc, p, sizeof(int) * m); } }
            else if (best < minDirt) { minDirt = best; memcpy(wd, p, sizeof(int) * m); wdb = d; }
        }
        return;
    }
    for (int v = 0; v < m; v++) if (!used[v] && !adj(p[k - 1], v)) { used[v] = 1; p[k] = v; gen(k + 1); used[v] = 0; }
}
int main(int argc, char **argv) {
    m = atoi(argv[1]);
    for (int f = 0; f < m; f++) { memset(used, 0, sizeof used); p[0] = f; used[f] = 1; gen(1); }
    printf("m=%d  least best chain among non-escaping tiles: without dirt ", m);
    if (minClean > 1000) printf("(none)"); else { printf("%d at", minClean); for (int i = 0; i < m; i++) printf(" %d", wc[i]); }
    printf(" ; with dirt ");
    if (minDirt > 1000) printf("(none)"); else { printf("%d at", minDirt); for (int i = 0; i < m; i++) printf(" %d", wd[i]); printf(" (dirt above %d)", wdb); }
    printf("\n");
    return 0;
}
