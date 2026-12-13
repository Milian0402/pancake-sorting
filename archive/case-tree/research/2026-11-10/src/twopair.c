// Two-pairings question: a stack of n values on a cycle has two pairings (odd, even).
// In position space these are two perfect matchings M1, M2 whose union is a Hamiltonian cycle.
// Q(n) = max over such (M1,M2) of min(d(M1), d(M2)), d = pair-up distance.
// Usage: twopair n threads
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <pthread.h>
#include <stdatomic.h>
static int n, NT; static uint64_t total; static uint8_t *dist;
static inline uint64_t rank_m(const int8_t *p) {
    uint32_t mask = (1u << n) - 1; uint64_t r = 0; int rem = n;
    while (mask) { int i = __builtin_ctz(mask); mask &= mask - 1; int j = p[i];
        int idx = __builtin_popcount(mask & ((1u << j) - 1)); r = r * (uint64_t)(rem - 1) + (uint64_t)idx; mask &= ~(1u << j); rem -= 2; }
    return r;
}
static inline void unrank_m(uint64_t r, int8_t *p) {
    int digs[16]; int k = n / 2;
    for (int t = k - 1; t >= 0; t--) { int rad = n - 1 - 2 * t; digs[t] = (int)(r % (uint64_t)rad); r /= (uint64_t)rad; }
    uint32_t mask = (1u << n) - 1;
    for (int t = 0; t < k; t++) { int i = __builtin_ctz(mask); mask &= mask - 1; uint32_t m = mask; int idx = digs[t];
        while (idx--) m &= m - 1; int j = __builtin_ctz(m); p[i] = (int8_t)j; p[j] = (int8_t)i; mask &= ~(1u << j); }
}
static int level;
static void *bfsw(void *arg) {
    long id = (long)arg; uint64_t lo = total * (uint64_t)id / NT, hi = total * (uint64_t)(id + 1) / NT; int8_t p[32], q[32];
    for (uint64_t s = lo; s < hi; s++) { if (dist[s] != level) continue; unrank_m(s, p);
        for (int k = 2; k <= n; k++) { for (int i = 0; i < n; i++) { int ni = i < k ? k - 1 - i : i; int pj = p[i]; q[ni] = (int8_t)(pj < k ? k - 1 - pj : pj); }
            uint64_t r = rank_m(q); if (dist[r] == 255) dist[r] = (uint8_t)(level + 1); } }
    return NULL;
}
static int8_t (*H)[24]; static uint64_t nH; static atomic_ullong nfound; static int8_t best1[24], best2[24]; static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static void *pairw(void *arg) {
    long id = (long)arg;
    for (uint64_t a = (uint64_t)id; a < nH; a += (uint64_t)NT) {
        if (atomic_load(&nfound) > 0) break;
        const int8_t *p = H[a];
        for (uint64_t b = a + 1; b < nH; b++) {
            const int8_t *q = H[b]; int x = 0, len = 0;
            do { x = q[(int)p[x]]; len += 2; } while (x != 0);
            if (len == n) { pthread_mutex_lock(&mu); if (!atomic_load(&nfound)) { memcpy(best1, p, n); memcpy(best2, q, n); } atomic_fetch_add(&nfound, 1); pthread_mutex_unlock(&mu); break; }
        }
    }
    return NULL;
}
int main(int argc, char **argv) {
    n = atoi(argv[1]); NT = argc > 2 ? atoi(argv[2]) : 8; uint64_t cap = argc > 3 ? strtoull(argv[3], 0, 10) : 3000000;
    total = 1; for (int r = n - 1; r >= 1; r -= 2) total *= (uint64_t)r;
    dist = malloc(total); memset(dist, 255, total);
    int8_t g[32]; for (int i = 0; i < n; i += 2) { g[i] = (int8_t)(i + 1); g[i + 1] = (int8_t)i; }
    dist[rank_m(g)] = 0; level = 0; pthread_t th[64];
    for (;;) { for (long t = 0; t < NT; t++) pthread_create(&th[t], NULL, bfsw, (void *)t); for (long t = 0; t < NT; t++) pthread_join(th[t], NULL);
        uint64_t c = 0; for (uint64_t s = 0; s < total; s++) c += dist[s] == level + 1; if (!c) break; level++; }
    printf("n=%d P=%d\n", n, level);
    for (int T = level; T >= n / 2; T--) {
        nH = 0; for (uint64_t s = 0; s < total; s++) nH += dist[s] >= T;
        if (nH > cap) { printf("  T=%d: |H|=%llu too many for exhaustive pairing, stopping\n", T, (unsigned long long)nH); break; }
        H = malloc(nH * 24); uint64_t k = 0; for (uint64_t s = 0; s < total; s++) if (dist[s] >= T) unrank_m(s, H[k++]);
        atomic_store(&nfound, 0);
        for (long t = 0; t < NT; t++) pthread_create(&th[t], NULL, pairw, (void *)t); for (long t = 0; t < NT; t++) pthread_join(th[t], NULL);
        printf("  T=%d: |H|=%llu  pair with Hamiltonian union: %s\n", T, (unsigned long long)nH, atomic_load(&nfound) ? "YES" : "no");
        if (atomic_load(&nfound)) {
            // print as a stack of values: walk the cycle
            int val[32]; int x = 0, v = 0; do { val[x] = v++; x = best1[x]; val[x] = v++; x = best2[x]; } while (x != 0);
            printf("  Q(%d)=%d  example stack:", n, T); for (int i = 0; i < n; i++) printf(" %d", val[i]); printf("\n"); break;
        }
        free(H);
    }
    return 0;
}
