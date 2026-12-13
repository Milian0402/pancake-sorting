// For each gadget read from stdin (one per line, values 1..s), build the direct sum with
// about NTARGET elements and compute M(w) = max adjacencies reachable with waste budget w
// (0-move costs 1, -1 move costs 2) for w = 0..W. Parallel across gadgets.
// Usage: slope NTARGET W threads < gadgets
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <pthread.h>
#include <stdatomic.h>
#define MAXN 128
static uint64_t Z[MAXN + 1][MAXN + 2];
static uint64_t rng = 88172645463325252ULL;
static uint64_t xr(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }
static inline int adj(int a, int b) { int d = a - b; return d == 1 || d == -1; }
#define TB 22
typedef struct { int n, W, p[MAXN + 1]; uint64_t *tt; int best[8]; uint64_t nodes; } ctx_t;
static void dfs(ctx_t *c, int wleft, int a) {
    int *p = c->p, n = c->n; if (++c->nodes > 400000000ULL) return;
    for (int u = c->W - wleft; u <= c->W; u++) if (a > c->best[u]) c->best[u] = a;
    uint64_t key = 0; for (int i = 0; i < n; i++) key ^= Z[i][p[i]];
    uint64_t kk = key & ~0xFULL; uint64_t *e = &c->tt[key >> (64 - TB)];
    if ((*e & ~0xFULL) == kk && (int)(*e & 0xF) >= wleft + 1) return;
    *e = kk | (uint64_t)(wleft + 1);
    for (int k = 2; k <= n; k++) {
        int dh = adj(p[0], p[k]) - adj(p[k - 1], p[k]);
        int cost = dh == 1 ? 0 : (dh == 0 ? 1 : 2);
        if (cost > wleft) continue;
        for (int i = 0, j = k - 1; i < j; i++, j--) { int t = p[i]; p[i] = p[j]; p[j] = t; }
        dfs(c, wleft - cost, a + dh);
        for (int i = 0, j = k - 1; i < j; i++, j--) { int t = p[i]; p[i] = p[j]; p[j] = t; }
    }
}
static int gad[20000][16], gs[20000], ng, NT, WW; static atomic_int nxt; static int res[20000][8];
static void *worker(void *arg) {
    (void)arg; ctx_t *c = malloc(sizeof *c); c->tt = malloc((size_t)8 << TB);
    for (;;) { int g = atomic_fetch_add(&nxt, 1); if (g >= ng) break;
        int s = gs[g], k = NT / s; c->n = s * k; c->W = WW;
        for (int i = 0; i < k; i++) for (int j = 0; j < s; j++) c->p[i * s + j] = gad[g][j] + s * i;
        c->p[c->n] = c->n + 1; memset(c->tt, 0, (size_t)8 << TB); for (int u = 0; u < 8; u++) c->best[u] = -1; c->nodes = 0;
        dfs(c, WW, 0);
        for (int u = 0; u <= WW; u++) res[g][u] = c->nodes > 400000000ULL ? -9 : c->best[u];
    }
    return NULL;
}
int main(int argc, char **argv) {
    NT = atoi(argv[1]); WW = atoi(argv[2]); int nt = atoi(argv[3]);
    for (int i = 0; i <= MAXN; i++) for (int v = 0; v <= MAXN + 1; v++) Z[i][v] = xr() ^ (xr() << 1);
    char line[4096];
    while (fgets(line, sizeof line, stdin)) { char *s = line, *end; int m = 0;
        for (;;) { long v = strtol(s, &end, 10); if (end == s) break; gad[ng][m++] = (int)v; s = end; }
        if (m) { gs[ng] = m; ng++; } }
    pthread_t th[64]; for (int t = 0; t < nt; t++) pthread_create(&th[t], NULL, worker, NULL);
    for (int t = 0; t < nt; t++) pthread_join(th[t], NULL);
    for (int g = 0; g < ng; g++) { printf("M:"); for (int u = 0; u <= WW; u++) printf(" %d", res[g][u]);
        printf(" | slope %d | s=%d G:", res[g][WW] - res[g][WW - 1], gs[g]); for (int j = 0; j < gs[g]; j++) printf(" %d", gad[g][j]); printf("\n"); }
    return 0;
}
