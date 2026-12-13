// Exhaustive BFS over S_n under prefix reversals. Distances to identity.
// Usage: bfs N [threads] [dump]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <pthread.h>

static int N;
static uint64_t FACT[21];
static uint8_t *dist;
static uint64_t TOTAL;
static int NT = 1;

static inline void unrank(uint64_t r, uint8_t *p) {
    // Lehmer: p values 1..N
    uint8_t el[16];
    for (int i = 0; i < N; i++) el[i] = i + 1;
    for (int i = 0; i < N; i++) {
        uint64_t f = FACT[N - 1 - i];
        int d = (int)(r / f); r %= f;
        p[i] = el[d];
        for (int j = d; j < N - 1 - i; j++) el[j] = el[j + 1];
    }
}
static inline uint64_t rank_(const uint8_t *p) {
    uint64_t r = 0; uint32_t used = 0;
    for (int i = 0; i < N; i++) {
        int v = p[i] - 1;
        int smaller = v - __builtin_popcount(used & ((1u << v) - 1));
        r += (uint64_t)smaller * FACT[N - 1 - i];
        used |= 1u << v;
    }
    return r;
}

typedef struct { int level; uint64_t lo, hi; uint64_t found; } job_t;

static void *worker(void *arg) {
    job_t *j = (job_t *)arg; uint8_t p[16], q[16]; uint64_t found = 0;
    uint8_t L = (uint8_t)j->level;
    for (uint64_t r = j->lo; r < j->hi; r++) {
        if (dist[r] != L) continue;
        unrank(r, p);
        for (int k = 2; k <= N; k++) {
            for (int i = 0; i < k; i++) q[i] = p[k - 1 - i];
            for (int i = k; i < N; i++) q[i] = p[i];
            uint64_t s = rank_(q);
            if (dist[s] == 255) { dist[s] = L + 1; found++; }
        }
    }
    j->found = found; return NULL;
}

int main(int argc, char **argv) {
    N = atoi(argv[1]); if (argc > 2) NT = atoi(argv[2]);
    int dump = argc > 3 ? atoi(argv[3]) : 0;
    FACT[0] = 1; for (int i = 1; i <= 20; i++) FACT[i] = FACT[i - 1] * i;
    TOTAL = FACT[N];
    dist = malloc(TOTAL); memset(dist, 255, TOTAL);
    dist[0] = 0;
    int level = 0;
    pthread_t th[64]; job_t jobs[64];
    for (;;) {
        uint64_t found = 0;
        for (int t = 0; t < NT; t++) {
            jobs[t].level = level; jobs[t].lo = TOTAL / NT * t; jobs[t].hi = (t == NT - 1) ? TOTAL : TOTAL / NT * (t + 1);
            pthread_create(&th[t], NULL, worker, &jobs[t]);
        }
        for (int t = 0; t < NT; t++) { pthread_join(th[t], NULL); found += jobs[t].found; }
        if (!found) break;
        level++;
    }
    // stats
    int maxd = level;
    uint64_t dcount[64] = {0};
    static uint64_t whist[16];
    static int maxw_SL[20][20]; // by singles, long runs (linear with plate)
    static uint64_t cnt_SL[20][20];
    memset(maxw_SL, -1, sizeof maxw_SL);
    int max_d_minus_2r = -100; uint64_t arg_r = 0;
    int max_d_minus_2rl = -100;
    int maxw = -100;
    uint8_t p[17];
    for (uint64_t r = 0; r < TOTAL; r++) {
        int d = dist[r]; dcount[d]++;
        unrank(r, p); p[N] = N + 1;
        int b = 0, S = 0, Lr = 0; int len = 1;
        for (int i = 0; i < N; i++) {
            int a = p[i] - p[i + 1]; int adj = (a == 1 || a == -1);
            if (!adj) { b++; if (len == 1) S++; else Lr++; len = 1; } else len++;
        }
        int w = d - b; if (w > maxw) maxw = w;
        if (w >= 0) whist[w]++;
        if (w > maxw_SL[S][Lr]) maxw_SL[S][Lr] = w;
        cnt_SL[S][Lr]++;
        // cyclic runs (no plate), values mod N
        int rc = 1;
        for (int i = 0; i + 1 < N; i++) {
            int a = (p[i] - p[i + 1] + N) % N; if (!(a == 1 || a == N - 1)) rc++;
        }
        if (d - 2 * rc > max_d_minus_2r) { max_d_minus_2r = d - 2 * rc; arg_r = r; }
        int rl = 1; for (int i = 0; i + 1 < N; i++) { int a = p[i] - p[i + 1]; if (!(a == 1 || a == -1)) rl++; }
        if (d - 2 * rl > max_d_minus_2rl) max_d_minus_2rl = d - 2 * rl;
    }
    printf("n=%d diameter=%d count_at_diameter=%llu\n", N, maxd, (unsigned long long)dcount[maxd]);
    printf("dist histogram:"); for (int d = 0; d <= maxd; d++) printf(" %llu", (unsigned long long)dcount[d]); printf("\n");
    printf("max waste (d-b)=%d ; waste histogram:", maxw); for (int w = 0; w <= maxw; w++) printf(" %llu", (unsigned long long)whist[w]); printf("\n");
    printf("max(d - 2*r_cyclic)=%d  max(d - 2*r_linear)=%d\n", max_d_minus_2r, max_d_minus_2rl);
    unrank(arg_r, p); printf("  argmax cyclic:"); for (int i = 0; i < N; i++) printf(" %d", p[i]); printf("\n");
    printf("max waste by (S singles, L long runs excluding plate run):\n");
    for (int S = 0; S <= N; S++) {
        int any = 0; for (int L = 0; L <= N; L++) if (cnt_SL[S][L]) any = 1;
        if (!any) continue;
        printf("  S=%2d:", S);
        for (int L = 0; L <= N / 2; L++) { if (cnt_SL[S][L]) printf(" L%d:%d", L, maxw_SL[S][L]); }
        printf("\n");
    }
    if (dump) {
        // dump perms with max waste (if few) and at diameter
        uint64_t shown = 0;
        for (uint64_t r = 0; r < TOTAL && shown < (uint64_t)dump; r++) {
            int d = dist[r]; unrank(r, p); p[N] = N + 1; int b = 0;
            for (int i = 0; i < N; i++) { int a = p[i] - p[i + 1]; if (!(a == 1 || a == -1)) b++; }
            if (d - b == maxw) { printf("W d=%d b=%d :", d, b); for (int i = 0; i < N; i++) printf(" %d", p[i]); printf("\n"); shown++; }
        }
    }
    // write dist table for reuse
    if (argc > 4) { FILE *f = fopen(argv[4], "wb"); fwrite(dist, 1, TOTAL, f); fclose(f); }
    return 0;
}
