// Exhaustive test of the chain lemma on small cyclic stacks.
// Stack: values 0..n-1, adjacency cyclic (v, v+1 mod n). All-singles stacks with top value 0.
// For each, the best glue-only chain from the top in published units
// (S+S glue +1, S+B +7, B+B +13; a flip costs 11, pays 12/18/24).
// Reports the distribution of the best chain value; "bad" = best <= 11.
// Usage: chainmin n [show [target [second]]]   (second: restrict the second pancake, to split the run)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int n, show, shown, second = -1;
static inline int adjv(int a, int b) { int d = a - b; if (d < 0) d += n; return d == 1 || d == n - 1; }
static inline void flip(int *p, int k) { for (int i = 0, j = k - 1; i < j; i++, j--) { int t = p[i]; p[i] = p[j]; p[j] = t; } }
static int runend(const int *p, int i) { int j = i; while (j + 1 < n && adjv(p[j], p[j + 1])) j++; return j; }
static int best, target;
static void chain(int *p, int acc) {
    if (acc > best) best = acc;
    if (best >= target) return;
    int top = p[0]; int te = runend(p, 0); int topsingle = (te == 0);
    if (te == n - 1) { best = 1000; return; }
    for (int s = 0; s < 2; s++) {
        int w = s ? (top + n - 1) % n : (top + 1) % n; int q = -1;
        for (int i = te + 1; i < n; i++) if (p[i] == w) { q = i; break; }
        if (q < 0) continue;
        if (adjv(p[q - 1], p[q])) continue;            // w is not the upper end of its run
        int wsingle = !(q + 1 < n && adjv(p[q], p[q + 1]));
        int gain = topsingle && wsingle ? 1 : (topsingle || wsingle ? 7 : 13);
        flip(p, q); chain(p, acc + gain); flip(p, q);
        if (best >= target) return;
    }
}
static long hist[64], total;
static int p[32], used[32];
static void gen(int k) {
    if (k == n) {
        int q[32]; memcpy(q, p, sizeof(int) * n);
        best = 0; chain(q, 0);
        int b = best > 40 ? 40 : best; hist[b]++; total++;
        if (best < target && shown < show) { shown++; printf("bad best=%d :", best); for (int i = 0; i < n; i++) printf(" %d", p[i]); printf("\n"); }
        return;
    }
    for (int v = 1; v < n; v++) if (!used[v] && !adjv(p[k - 1], v) && (k != 1 || second < 0 || v == second)) { used[v] = 1; p[k] = v; gen(k + 1); used[v] = 0; }
}
int main(int argc, char **argv) {
    n = atoi(argv[1]); show = argc > 2 ? atoi(argv[2]) : 0; target = argc > 3 ? atoi(argv[3]) : 12; second = argc > 4 ? atoi(argv[4]) : -1;
    p[0] = 0; used[0] = 1; gen(1);
    printf("n=%d stacks=%ld\n", n, total);
    for (int i = 0; i <= 40; i++) if (hist[i]) printf("  best=%d%s : %ld\n", i, i == 40 ? "+" : "", hist[i]);
    return 0;
}
