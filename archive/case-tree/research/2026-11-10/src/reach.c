// For a stack, compute for each waste budget w the max number of adjacencies reachable
// using only +1 moves and at most w waste units (0-move = 1 unit, -1 move = 2 units).
// Prints, per w, the max adjacency count and a few witness states.
// Usage: reach maxw < stack
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXN 128
static int n, p[MAXN + 1];
static uint64_t Z[MAXN + 1][MAXN + 2];
static uint64_t rng = 88172645463325252ULL;
static uint64_t xr(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }
static inline int adj(int a, int b) { int d = a - b; return d == 1 || d == -1; }
#define TB 26
static uint64_t *tt; // key|wleft : visited with at least this much waste left
static int best[16]; static int bestp[16][MAXN]; static int W;
static uint64_t nodes;
static void dfs(int wleft, int a) {
    nodes++;
    int used = W - wleft;
    for (int u = used; u <= W; u++) if (a > best[u]) { best[u] = a; memcpy(bestp[u], p, sizeof(int) * n); }
    uint64_t key = 0; for (int i = 0; i < n; i++) key ^= Z[i][p[i]];
    uint64_t kk = key & ~0xFULL; uint64_t *e = &tt[key >> (64 - TB)];
    if ((*e & ~0xFULL) == kk && (int)(*e & 0xF) >= wleft + 1) return;
    if ((*e & ~0xFULL) != kk || (int)(*e & 0xF) < wleft + 1) *e = kk | (uint64_t)(wleft + 1);
    for (int k = 2; k <= n; k++) {
        int dh = (adj(p[0], p[k])) - (adj(p[k - 1], p[k])); // change in adjacencies
        int cost = dh == 1 ? 0 : (dh == 0 ? 1 : 2);
        if (cost > wleft) continue;
        for (int i = 0, j = k - 1; i < j; i++, j--) { int t = p[i]; p[i] = p[j]; p[j] = t; }
        dfs(wleft - cost, a + dh);
        for (int i = 0, j = k - 1; i < j; i++, j--) { int t = p[i]; p[i] = p[j]; p[j] = t; }
    }
}
int main(int argc, char **argv) {
    W = atoi(argv[1]);
    tt = calloc((size_t)1 << TB, 8);
    for (int i = 0; i <= MAXN; i++) for (int v = 0; v <= MAXN + 1; v++) Z[i][v] = xr() ^ (xr() << 1);
    char line[8192];
    while (fgets(line, sizeof line, stdin)) {
        n = 0; char *s = line, *end;
        for (;;) { long v = strtol(s, &end, 10); if (end == s) break; p[n++] = (int)v; s = end; }
        if (!n) continue; p[n] = n + 1;
        int a0 = 0; for (int i = 0; i < n; i++) a0 += adj(p[i], p[i + 1]);
        memset(tt, 0, (size_t)8 << TB); memset(best, -1, sizeof best); nodes = 0;
        dfs(W, a0);
        printf("n=%d nodes=%llu\n", n, (unsigned long long)nodes);
        for (int u = 0; u <= W; u++) {
            printf(" waste<=%d: max adjacencies %d   state:", u, best[u]);
            // print runs
            int *q = bestp[u]; int i = 0;
            while (i < n) { int j = i; while (j + 1 < n && adj(q[j], q[j + 1])) j++;
                if (j == i) printf(" %d", q[i]); else printf(" [%d..%d]", q[i], q[j]); i = j + 1; }
            printf("\n");
        }
    }
    return 0;
}
