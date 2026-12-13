// Sweep all adjacency-free gadgets G of size s. For each, compute the exact waste W_k of the
// k-fold direct sum G^(+k) for k = 1..K, capped: a level is reported as CAP+1 if no sorting word
// with waste <= CAP exists. Parallel across gadgets.
// Usage: sweep s K CAP threads
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <pthread.h>
#include <stdatomic.h>

#define MAXN 80
static int S, K, CAP;
static uint64_t Z[MAXN + 1][MAXN + 2];
static uint64_t rng = 88172645463325252ULL;
static uint64_t xr(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }
static inline int adj(int a, int b) { int d = a - b; return d == 1 || d == -1; }

#define TTBITS 20
typedef struct { int n; int p[MAXN + 1]; uint64_t *tt; uint64_t nodes; } ctx_t;

static int dfs(ctx_t *c, int rem, int h) {
    int *p = c->p; int n = c->n;
    if (h == 0) return 1;
    if (h > rem) return 0;
    c->nodes++;
    uint64_t key = 0; for (int i = 0; i < n; i++) key ^= Z[i][p[i]];
    uint64_t kk = key & ~0xFFULL; uint64_t *e = &c->tt[key & ((1u << TTBITS) - 1)];
    if ((*e & ~0xFFULL) == kk && (int)(*e & 0xFF) >= rem) return 0;
    int slack = rem - h;
    for (int pass = 0; pass < 3; pass++) {
        if (pass == 1 && slack < 1) break;
        if (pass == 2 && slack < 2) break;
        for (int k = 2; k <= n; k++) {
            int dh = (!adj(p[0], p[k])) - (!adj(p[k - 1], p[k]));
            if (dh != pass - 1) continue;
            for (int i = 0, j = k - 1; i < j; i++, j--) { int t = p[i]; p[i] = p[j]; p[j] = t; }
            int r = dfs(c, rem - 1, h + dh);
            for (int i = 0, j = k - 1; i < j; i++, j--) { int t = p[i]; p[i] = p[j]; p[j] = t; }
            if (r) return 1;
        }
    }
    if ((*e & ~0xFFULL) != kk || (int)(*e & 0xFF) < rem) *e = kk | (uint64_t)rem;
    return 0;
}

static int waste_capped(ctx_t *c, int cap) {
    int n = c->n; c->p[n] = n + 1;
    int b = 0; for (int i = 0; i < n; i++) b += !adj(c->p[i], c->p[i + 1]);
    for (int w = 0; w <= cap; w++) {
        memset(c->tt, 0, sizeof(uint64_t) << TTBITS);
        if (dfs(c, b + w, b)) return w;
    }
    return cap + 1;
}

static int (*gad)[16]; static int ngad; static atomic_int nextg;
static int (*res)[12];

static void *worker(void *arg) {
    (void)arg; ctx_t *c = malloc(sizeof(ctx_t)); c->tt = malloc(sizeof(uint64_t) << TTBITS);
    for (;;) {
        int g = atomic_fetch_add(&nextg, 1); if (g >= ngad) break;
        int prev = 0;
        for (int k = 1; k <= K; k++) {
            c->n = S * k; c->nodes = 0;
            for (int i = 0; i < k; i++) for (int j = 0; j < S; j++) c->p[i * S + j] = gad[g][j] + S * i;
            int w = waste_capped(c, CAP);
            res[g][k] = w; prev = w;
            if (k >= 2 && w == 0) { for (int kk = k + 1; kk <= K; kk++) res[g][kk] = -1; break; } // skip: uninteresting
        }
        (void)prev;
    }
    return NULL;
}

int main(int argc, char **argv) {
    S = atoi(argv[1]); K = atoi(argv[2]); CAP = atoi(argv[3]); int nt = atoi(argv[4]);
    for (int i = 0; i <= MAXN; i++) for (int v = 0; v <= MAXN + 1; v++) Z[i][v] = xr() ^ (xr() << 1);
    // enumerate gadgets: permutations of 1..S with no internal adjacency, last != S (plate), and
    // no adjacency across the sum boundary: |g[0] + S - g[S-1]| != 1
    int cap = 4000000; gad = malloc(sizeof(int[16]) * cap); ngad = 0;
    int p[16]; for (int i = 0; i < S; i++) p[i] = i + 1;
    // simple lexicographic next_permutation
    for (;;) {
        int ok = 1;
        for (int i = 0; i + 1 < S && ok; i++) if (adj(p[i], p[i + 1])) ok = 0;
        if (ok && p[S - 1] == S) ok = 0;
        if (ok && adj(p[0] + S, p[S - 1])) ok = 0;
        if (ok) { memcpy(gad[ngad], p, sizeof(int) * S); ngad++; }
        int i = S - 2; while (i >= 0 && p[i] > p[i + 1]) i--;
        if (i < 0) break;
        int j = S - 1; while (p[j] < p[i]) j--;
        int t = p[i]; p[i] = p[j]; p[j] = t;
        for (int a = i + 1, b2 = S - 1; a < b2; a++, b2--) { t = p[a]; p[a] = p[b2]; p[b2] = t; }
    }
    res = calloc(ngad, sizeof(int[12]));
    pthread_t th[64];
    for (int t = 0; t < nt; t++) pthread_create(&th[t], NULL, worker, NULL);
    for (int t = 0; t < nt; t++) pthread_join(th[t], NULL);
    // summary: histogram of profiles
    fprintf(stderr, "s=%d gadgets=%d\n", S, ngad);
    for (int g = 0; g < ngad; g++) {
        printf("W:");
        for (int k = 1; k <= K; k++) printf(" %d", res[g][k]);
        printf(" | G:");
        for (int j = 0; j < S; j++) printf(" %d", gad[g][j]);
        printf("\n");
    }
    return 0;
}
