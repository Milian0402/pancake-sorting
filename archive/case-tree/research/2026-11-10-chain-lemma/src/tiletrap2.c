// Closed tiles that trap every chain (open-world counterexamples to "every restart pays").
// A tile is a stack of the m consecutive values 0..m-1 with no two neighbours consecutive (all singles).
// From its top, every glue-only chain is explored. A chain "escapes" if its top ever has a value
// neighbour outside the tile (-1 or m). A tile is a TRAP if no chain escapes and the best chain is worth
// at most 11 published units (S+S +1, S+B +7, B+B +13). Placed on top of any larger stack (values
// shifted), a trap is a restart point whose chain does not pay for the restart flip.
// Usage: tiletrap2 m first [show [cap]]   (first = value of the top pancake, to split the run;
//        cap = stop exploring a tile once a chain reaches this value, default 12; the least best value
//        among non-escaping tiles is reported, exact when it is below cap)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int m, show, shown, CAP = 12, minbest = 1 << 30, minp[32];
static inline int adj(int a, int b) { int d = a - b; return d == 1 || d == -1; }
static inline void flip(int *p, int k) { for (int i = 0, j = k - 1; i < j; i++, j--) { int t = p[i]; p[i] = p[j]; p[j] = t; } }
static int best, escaped;
static void chain(int *p, int acc) {
    if (acc > best) best = acc;
    if (best >= CAP || escaped) return;
    int top = p[0]; int te = 0; while (te + 1 < m && adj(p[te], p[te + 1])) te++;
    if (te == m - 1) { escaped = 1; return; }
    for (int s = 0; s < 2; s++) {
        int w = s ? top - 1 : top + 1;
        if (te > 0 && w == p[1]) continue;                       // inner neighbour of the top block
        if (w < 0 || w >= m) { escaped = 1; return; }
        int q = -1; for (int i = te + 1; i < m; i++) if (p[i] == w) { q = i; break; }
        if (q < 0 || adj(p[q - 1], p[q])) continue;
        int wsingle = !(q + 1 < m && adj(p[q], p[q + 1]));
        int gain = (te == 0 && wsingle) ? 1 : ((te == 0 || wsingle) ? 7 : 13);
        flip(p, q); chain(p, acc + gain); flip(p, q);
        if (best >= CAP || escaped) return;
    }
}
static long total, traps, hist[16];
static int p[32], used[32];
static void gen(int k) {
    if (k == m) {
        int q[32]; memcpy(q, p, sizeof(int) * m); best = 0; escaped = 0; chain(q, 0); total++;
        if (!escaped && best < minbest) { minbest = best; memcpy(minp, p, sizeof(int) * m); }
        if (!escaped && best <= 11) { traps++; hist[best]++; if (shown < show) { shown++; printf("TRAP best=%d :", best); for (int i = 0; i < m; i++) printf(" %d", p[i]); printf("\n"); } }
        return;
    }
    for (int v = 0; v < m; v++) if (!used[v] && !adj(p[k - 1], v)) { used[v] = 1; p[k] = v; gen(k + 1); used[v] = 0; }
}
int main(int argc, char **argv) {
    m = atoi(argv[1]); int first = atoi(argv[2]); show = argc > 3 ? atoi(argv[3]) : 0; if (argc > 4) CAP = atoi(argv[4]);
    p[0] = first; used[first] = 1; gen(1);
    printf("m=%d first=%d tiles=%ld traps=%ld", m, first, total, traps); for (int i = 0; i <= 11; i++) if (hist[i]) printf(" best%d:%ld", i, hist[i]); if (minbest < 1000) { printf(" minbest=%d at", minbest); for (int i = 0; i < m; i++) printf(" %d", minp[i]); }
    printf("\n");
    return 0;
}
