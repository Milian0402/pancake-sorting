// Exact worst case of the "pair-up" problem: n positions (top first), a perfect matching on them.
// A move reverses a prefix. Goal: every matched pair occupies two neighbouring positions.
// BFS from the unique goal matching {(0,1),(2,3),...} over all (n-1)!! matchings.
// Usage: pairup n [threads [dumpcount]]
#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int n, NT;
static uint64_t total;
static atomic_uchar *dist;
static uint32_t full_mask;

static inline uint32_t position_mask(int size) {
    // The full 32-position case shifts by zero.
    return UINT32_MAX >> (32 - size);
}

static inline uint64_t rank_m(const int8_t *p) {
    uint32_t mask = full_mask;
    uint64_t r = 0;
    int rem = n;
    while (mask) {
        int i = __builtin_ctz(mask);
        mask &= mask - 1;
        int j = p[i];
        int idx = __builtin_popcount(mask & ((1u << j) - 1));
        r = r * (uint64_t)(rem - 1) + (uint64_t)idx;
        mask &= ~(1u << j);
        rem -= 2;
    }
    return r;
}

static inline void unrank_m(uint64_t r, int8_t *p) {
    // digits: most significant first with radices n-1, n-3, ..., 1
    int digs[16];
    int k = n / 2;
    for (int t = k - 1; t >= 0; t--) {
        int rad = n - 1 - 2 * t;
        digs[t] = (int)(r % (uint64_t)rad);
        r /= (uint64_t)rad;
    }
    uint32_t mask = full_mask;
    for (int t = 0; t < k; t++) {
        int i = __builtin_ctz(mask);
        mask &= mask - 1;
        uint32_t m = mask;
        int idx = digs[t];
        while (idx--) m &= m - 1;
        int j = __builtin_ctz(m);
        p[i] = (int8_t)j;
        p[j] = (int8_t)i;
        mask &= ~(1u << j);
    }
}

static int level;
struct worker_data {
    uint64_t lo, hi, found;
};

static void *worker(void *arg) {
    struct worker_data *job = arg;
    int8_t p[32], q[32];
    uint64_t f = 0;
    for (uint64_t s = job->lo; s < job->hi; s++) {
        if (atomic_load_explicit(&dist[s], memory_order_relaxed) != level) continue;
        unrank_m(s, p);
        for (int k = 2; k <= n; k++) {
            // reverse prefix of length k: position i -> k-1-i for i<k
            for (int i = 0; i < n; i++) {
                int ni = i < k ? k - 1 - i : i;
                int pj = p[i];
                int nj = pj < k ? k - 1 - pj : pj;
                q[ni] = (int8_t)nj;
            }
            uint64_t r = rank_m(q);
            // Only the first discoverer counts this matching. A level ends
            // with pthread_join, so no worker can expand it until the next level.
            if (atomic_load_explicit(&dist[r], memory_order_relaxed) == UCHAR_MAX) {
                unsigned char unseen = UCHAR_MAX;
                if (atomic_compare_exchange_strong_explicit(
                        &dist[r], &unseen, (unsigned char)(level + 1),
                        memory_order_relaxed, memory_order_relaxed))
                    f++;
            }
        }
    }
    job->found = f;
    return NULL;
}

static int number(const char *s) {
    char *end;
    errno = 0;
    long value = strtol(s, &end, 10);
    if (errno || end == s || *end != '\0' || value < 0 || value > INT_MAX) return -1;
    return (int)value;
}

int main(int argc, char **argv) {
    n = argc > 1 ? number(argv[1]) : -1;
    NT = argc > 2 ? number(argv[2]) : 8;
    int dump = argc > 3 ? number(argv[3]) : 5;
    if (argc > 4 || n < 2 || n > 32 || n % 2 || NT < 1 || NT > 64 || dump < 0) {
        fprintf(stderr, "Usage: pairup even_n_from_2_to_32 [threads_from_1_to_64 [dumpcount]]\n");
        return 2;
    }
    full_mask = position_mask(n);
    total = 1;
    for (int r = n - 1; r >= 1; r -= 2) total *= (uint64_t)r;
    if (total > SIZE_MAX / sizeof *dist || !(dist = malloc(total * sizeof *dist))) {
        fprintf(stderr, "Cannot allocate distances for %" PRIu64 " matchings\n", total);
        return 1;
    }
    for (uint64_t s = 0; s < total; s++) atomic_init(&dist[s], UCHAR_MAX);
    int8_t g[32];
    for (int i = 0; i < n; i += 2) {
        g[i] = (int8_t)(i + 1);
        g[i + 1] = (int8_t)i;
    }
    dist[rank_m(g)] = 0;
    level = 0;
    uint64_t counts[64] = {1};
    pthread_t th[64];
    struct worker_data jobs[64];
    for (int t = 0; t < NT; t++) {
        jobs[t].lo = total * t / NT;
        jobs[t].hi = total * (t + 1) / NT;
    }
    for (;;) {
        for (int t = 0; t < NT; t++) {
            int err = pthread_create(&th[t], NULL, worker, &jobs[t]);
            if (err) {
                fprintf(stderr, "pthread_create: %s\n", strerror(err));
                exit(EXIT_FAILURE);
            }
        }
        uint64_t c = 0;
        for (int t = 0; t < NT; t++) {
            int err = pthread_join(th[t], NULL);
            if (err) {
                fprintf(stderr, "pthread_join: %s\n", strerror(err));
                exit(EXIT_FAILURE);
            }
            c += jobs[t].found;
        }
        if (!c) break;
        counts[++level] = c;
    }
    printf("n=%d states=%" PRIu64 " max=%d (n/2=%d, excess=%d)\n", n, total, level, n / 2, level - n / 2);
    for (int l = 0; l <= level; l++) printf("  d=%d: %" PRIu64 "\n", l, counts[l]);
    int shown = 0;
    for (uint64_t s = 0; s < total && shown < dump; s++) {
        if (dist[s] != level) continue;
        int8_t p[32];
        unrank_m(s, p);
        int lab[32], nl = 0;
        printf("  worst:");
        for (int i = 0; i < n; i++) {
            lab[i] = p[i] > i ? nl++ : lab[(int)p[i]];
            printf(" %c", 'a' + lab[i]);
        }
        printf("\n");
        shown++;
    }
    free(dist);
    return 0;
}
