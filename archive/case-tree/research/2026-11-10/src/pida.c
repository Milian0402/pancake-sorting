// Parallel exact prefix-reversal distance: IDA* with breakpoint heuristic, shared transposition table.
// Reads one permutation per line (values 1..n, top first).
// Usage: pida minwaste maxwaste tablebits threads
// For each waste level w from minwaste: exhaustive search for a sorting word of length b+w.
// Level w is only meaningful as a proof of "waste > w" if all lower levels were exhausted too (or known).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <pthread.h>
#include <stdatomic.h>

#define MAXN 128
static int n;
static uint64_t Z[MAXN + 1][MAXN + 2];
static _Atomic uint64_t *tt; static uint64_t ttmask;
static atomic_int solved;
static atomic_ullong total_nodes;
static int best_sol[4 * MAXN], best_len;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;

typedef struct { int p[MAXN + 1]; int g, rem, h; int pre[8]; } task_t;
static task_t *tasks; static int ntasks; static atomic_int next_task;

static uint64_t rng = 88172645463325252ULL;
static uint64_t xr(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }
static inline int adj(int a, int b) { int d = a - b; return d == 1 || d == -1; }

typedef struct { int p[MAXN + 1]; int sol[4 * MAXN]; uint64_t nodes; } ctx_t;

static int dfs(ctx_t *c, int g, int rem, int h) {
    int *p = c->p;
    if (h == 0) {
        pthread_mutex_lock(&mu);
        if (!atomic_load(&solved)) { atomic_store(&solved, 1); best_len = g; memcpy(best_sol, c->sol, sizeof(int) * g); }
        pthread_mutex_unlock(&mu);
        return 1;
    }
    if (h > rem) return 0;
    if ((++c->nodes & 0xFFFF) == 0 && atomic_load(&solved)) return 1;
    uint64_t key = 0; for (int i = 0; i < n; i++) key ^= Z[i][p[i]];
    uint64_t kk = key & ~0xFFULL;
    uint64_t e = atomic_load_explicit(&tt[key & ttmask], memory_order_relaxed);
    if ((e & ~0xFFULL) == kk && (int)(e & 0xFF) >= rem) return 0;
    int slack = rem - h;
    for (int pass = 0; pass < 3; pass++) {
        if (pass == 1 && slack < 1) break;
        if (pass == 2 && slack < 2) break;
        for (int k = 2; k <= n; k++) {
            int dh = (!adj(p[0], p[k])) - (!adj(p[k - 1], p[k]));
            if (dh != pass - 1) continue;
            for (int i = 0, j = k - 1; i < j; i++, j--) { int t = p[i]; p[i] = p[j]; p[j] = t; }
            c->sol[g] = k;
            int r = dfs(c, g + 1, rem - 1, h + dh);
            for (int i = 0, j = k - 1; i < j; i++, j--) { int t = p[i]; p[i] = p[j]; p[j] = t; }
            if (r) return 1;
        }
    }
    e = atomic_load_explicit(&tt[key & ttmask], memory_order_relaxed);
    if ((e & ~0xFFULL) != kk || (int)(e & 0xFF) < rem)
        atomic_store_explicit(&tt[key & ttmask], kk | (uint64_t)rem, memory_order_relaxed);
    return 0;
}

static void *worker(void *arg) {
    (void)arg; ctx_t *c = malloc(sizeof(ctx_t)); c->nodes = 0;
    for (;;) {
        int t = atomic_fetch_add(&next_task, 1);
        if (t >= ntasks || atomic_load(&solved)) break;
        memcpy(c->p, tasks[t].p, sizeof(int) * (n + 1));
        for (int i = 0; i < tasks[t].g; i++) c->sol[i] = tasks[t].pre[i];
        dfs(c, tasks[t].g, tasks[t].rem, tasks[t].h);
    }
    atomic_fetch_add(&total_nodes, c->nodes); free(c); return NULL;
}

static void gen_tasks(int *p, int g, int rem, int h, int depth, int *pre) {
    if (h > rem) return;
    if (depth == 0 || h == 0) {
        task_t *t = &tasks[ntasks++]; memcpy(t->p, p, sizeof(int) * (n + 1)); t->g = g; t->rem = rem; t->h = h;
        for (int i = 0; i < g; i++) t->pre[i] = pre[i];
        return;
    }
    for (int k = 2; k <= n; k++) {
        int dh = (!adj(p[0], p[k])) - (!adj(p[k - 1], p[k]));
        for (int i = 0, j = k - 1; i < j; i++, j--) { int t = p[i]; p[i] = p[j]; p[j] = t; }
        pre[g] = k;
        gen_tasks(p, g + 1, rem - 1, h + dh, depth - 1, pre);
        for (int i = 0, j = k - 1; i < j; i++, j--) { int t = p[i]; p[i] = p[j]; p[j] = t; }
    }
}

int main(int argc, char **argv) {
    int minwaste = argc > 1 ? atoi(argv[1]) : 0;
    int maxwaste = argc > 2 ? atoi(argv[2]) : 99;
    int bits = argc > 3 ? atoi(argv[3]) : 26;
    int nt = argc > 4 ? atoi(argv[4]) : 8;
    tt = calloc((size_t)1 << bits, sizeof(uint64_t)); ttmask = ((uint64_t)1 << bits) - 1;
    for (int i = 0; i <= MAXN; i++) for (int v = 0; v <= MAXN + 1; v++) Z[i][v] = xr() ^ (xr() << 1);
    tasks = malloc(sizeof(task_t) * 20000);
    char line[8192];
    while (fgets(line, sizeof line, stdin)) {
        int p[MAXN + 1]; n = 0; char *s = line; char *end;
        for (;;) { long v = strtol(s, &end, 10); if (end == s) break; p[n++] = (int)v; s = end; }
        if (n == 0) continue;
        p[n] = n + 1;
        int b = 0; for (int i = 0; i < n; i++) b += !adj(p[i], p[i + 1]);
        int found = 0, w;
        for (w = minwaste; w <= maxwaste; w++) {
            memset(tt, 0, ((size_t)1 << bits) * sizeof(uint64_t));
            atomic_store(&solved, 0); atomic_store(&total_nodes, 0); atomic_store(&next_task, 0);
            ntasks = 0; int pre[8];
            gen_tasks(p, 0, b + w, b, 2, pre);
            pthread_t th[64];
            for (int t = 0; t < nt; t++) pthread_create(&th[t], NULL, worker, NULL);
            for (int t = 0; t < nt; t++) pthread_join(th[t], NULL);
            if (atomic_load(&solved)) { found = 1; break; }
            fprintf(stderr, "  n=%d: no word of length b+%d=%d (tasks %d, nodes %llu)\n", n, w, b + w, ntasks, (unsigned long long)atomic_load(&total_nodes));
        }
        if (found) {
            printf("n=%d b=%d d<=%d waste<=%d (exact if lower levels exhausted) nodes=%llu |", n, b, best_len, best_len - b, (unsigned long long)atomic_load(&total_nodes));
            for (int i = 0; i < best_len; i++) printf(" %d", best_sol[i]);
            printf("\n");
        } else printf("n=%d b=%d waste>%d\n", n, b, maxwaste);
        fflush(stdout);
    }
    return 0;
}
