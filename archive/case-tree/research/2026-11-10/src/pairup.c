// Exact worst case of the "pair-up" problem: n positions (top first), a perfect matching on them.
// A move reverses a prefix. Goal: every matched pair occupies two neighbouring positions.
// BFS from the unique goal matching {(0,1),(2,3),...} over all (n-1)!! matchings.
// Usage: pairup n threads [dumpcount]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <pthread.h>
#include <stdatomic.h>
static int n, NT;
static uint64_t total;
static uint8_t *dist;
static uint64_t radix_mul[32];
static inline uint64_t rank_m(const int8_t *p) {
    uint32_t mask = (n == 32) ? 0xFFFFFFFFu : ((1u << n) - 1);
    uint64_t r = 0; int rem = n;
    while (mask) {
        int i = __builtin_ctz(mask); mask &= mask - 1;
        int j = p[i];
        int idx = __builtin_popcount(mask & ((1u << j) - 1));
        r = r * (uint64_t)(rem - 1) + (uint64_t)idx;
        mask &= ~(1u << j); rem -= 2;
    }
    return r;
}
static inline void unrank_m(uint64_t r, int8_t *p) {
    // digits: most significant first with radices n-1, n-3, ..., 1
    int digs[16]; int k = n / 2;
    for (int t = k - 1; t >= 0; t--) { int rad = n - 1 - 2 * t; digs[t] = (int)(r % (uint64_t)rad); r /= (uint64_t)rad; }
    uint32_t mask = (1u << n) - 1;
    for (int t = 0; t < k; t++) {
        int i = __builtin_ctz(mask); mask &= mask - 1;
        uint32_t m = mask; int idx = digs[t];
        while (idx--) m &= m - 1;
        int j = __builtin_ctz(m);
        p[i] = (int8_t)j; p[j] = (int8_t)i; mask &= ~(1u << j);
    }
}
static int level; static atomic_ullong found;
static void *worker(void *arg) {
    long id = (long)arg; uint64_t lo = total * (uint64_t)id / NT, hi = total * (uint64_t)(id + 1) / NT;
    int8_t p[32], q[32]; uint64_t f = 0;
    for (uint64_t s = lo; s < hi; s++) {
        if (dist[s] != level) continue;
        unrank_m(s, p);
        for (int k = 2; k <= n; k++) {
            // reverse prefix of length k: position i -> k-1-i for i<k
            for (int i = 0; i < n; i++) {
                int ni = i < k ? k - 1 - i : i; int pj = p[i]; int nj = pj < k ? k - 1 - pj : pj;
                q[ni] = (int8_t)nj;
            }
            uint64_t r = rank_m(q);
            if (dist[r] == 255) { dist[r] = (uint8_t)(level + 1); f++; }
        }
    }
    atomic_fetch_add(&found, f); return NULL;
}
int main(int argc, char **argv) {
    n = atoi(argv[1]); NT = argc > 2 ? atoi(argv[2]) : 8; int dump = argc > 3 ? atoi(argv[3]) : 5;
    total = 1; for (int r = n - 1; r >= 1; r -= 2) total *= (uint64_t)r;
    dist = malloc(total); memset(dist, 255, total);
    int8_t g[32]; for (int i = 0; i < n; i += 2) { g[i] = (int8_t)(i + 1); g[i + 1] = (int8_t)i; }
    dist[rank_m(g)] = 0; level = 0;
    uint64_t counts[64] = {1}; pthread_t th[64];
    for (;;) {
        atomic_store(&found, 0);
        for (long t = 0; t < NT; t++) pthread_create(&th[t], NULL, worker, (void *)t);
        for (long t = 0; t < NT; t++) pthread_join(th[t], NULL);
        // recount exactly (races may double count)
        uint64_t c = 0; for (uint64_t s = 0; s < total; s++) c += dist[s] == level + 1;
        if (!c) break; level++; counts[level] = c;
    }
    printf("n=%d states=%llu max=%d (n/2=%d, excess=%d)\n", n, (unsigned long long)total, level, n / 2, level - n / 2);
    for (int l = 0; l <= level; l++) printf("  d=%d: %llu\n", l, (unsigned long long)counts[l]);
    int shown = 0;
    for (uint64_t s = 0; s < total && shown < dump; s++) if (dist[s] == level) {
        int8_t p[32]; unrank_m(s, p); int lab[32], nl = 0; printf("  worst:");
        for (int i = 0; i < n; i++) { if (p[i] > i) lab[i] = nl++; else lab[i] = lab[(int)p[i]]; printf(" %c", 'a' + lab[i]); }
        printf("\n"); shown++;
    }
    return 0;
}
