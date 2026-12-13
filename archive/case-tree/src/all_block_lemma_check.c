/* Exhaustive check of the proposed ALL-BLOCK LEMMA.
 *
 * Claim (2026-08-19): if S = 0, i.e. the stack is B
 * intact paired blocks (pancakes 2t and 2t+1 adjacent, either
 * orientation, blocks in any order), then those blocks can be combined
 * into ONE target-cycle run using at most 2B - 2 prefix reversals.
 * Since each merge lowers nu by 2 and costs 2, that phase pays exactly,
 * so orientation is not an obstruction once all pairs are formed.
 *
 * Verification: complete backward BFS over all n! permutations from the
 * goal set (every single cyclic run: the 2n rotations of the identity
 * and of its reverse), then check EVERY all-blocks configuration
 * (B! * 2^B of them) against the bound 2B - 2.
 *
 * Reports the worst distance over the family and whether the bound
 * holds, plus the worst-case configuration.
 *
 * Build: cc -O2 -o all_block_lemma_check src/all_block_lemma_check.c
 * Run:   ./all_block_lemma_check <max_B>
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 12

static uint64_t FACT[MAXN + 1];

static void init_fact(void) {
    FACT[0] = 1;
    for (int i = 1; i <= MAXN; ++i) FACT[i] = FACT[i - 1] * (uint64_t)i;
}

static void unrank(uint64_t r, int n, uint8_t *p) {
    int avail[MAXN];
    for (int i = 0; i < n; ++i) avail[i] = i;
    int m = n;
    for (int i = 0; i < n; ++i) {
        uint64_t f = FACT[n - 1 - i];
        int idx = (int)(r / f);
        r %= f;
        p[i] = (uint8_t)avail[idx];
        for (int j = idx; j < m - 1; ++j) avail[j] = avail[j + 1];
        --m;
    }
}

static uint64_t rank_of(const uint8_t *p, int n) {
    uint64_t r = 0;
    uint16_t seen = 0;
    for (int i = 0; i < n; ++i) {
        int v = p[i];
        uint16_t below = (uint16_t)(seen & ((1u << v) - 1));
        r += (uint64_t)(v - __builtin_popcount(below)) * FACT[n - 1 - i];
        seen |= (uint16_t)(1u << v);
    }
    return r;
}

int main(int argc, char **argv) {
    init_fact();
    int maxB = (argc > 1) ? atoi(argv[1]) : 5;

    for (int B = 2; B <= maxB; ++B) {
        int n = 2 * B;
        if (n > MAXN) break;
        uint64_t total = FACT[n];
        uint8_t *dist = malloc(total);
        if (!dist) { fprintf(stderr, "alloc failed B=%d\n", B); return 2; }
        memset(dist, 0xFF, total);

        /* goal set: all single cyclic runs (2n states) */
        uint8_t g[MAXN];
        for (int start = 0; start < n; ++start) {
            for (int dir = 0; dir < 2; ++dir) {
                for (int i = 0; i < n; ++i) {
                    int v = dir ? (start - i + 2 * n) % n : (start + i) % n;
                    g[i] = (uint8_t)v;
                }
                dist[rank_of(g, n)] = 0;
            }
        }

        int level = 0;
        for (;;) {
            uint64_t added = 0;
            for (uint64_t r = 0; r < total; ++r) {
                if (dist[r] != level) continue;
                uint8_t p[MAXN], q[MAXN];
                unrank(r, n, p);
                for (int k = 2; k <= n; ++k) {
                    for (int i = 0; i < n; ++i) q[i] = p[i];
                    for (int i = 0; i < k; ++i) q[i] = p[k - 1 - i];
                    uint64_t rr = rank_of(q, n);
                    if (dist[rr] == 0xFF) { dist[rr] = (uint8_t)(level + 1); ++added; }
                }
            }
            if (!added) break;
            ++level;
        }

        /* enumerate every all-blocks configuration: B! orders x 2^B flips */
        int order[MAXN];
        for (int i = 0; i < B; ++i) order[i] = i;
        int worst = -1, count = 0;
        uint8_t wit[MAXN];
        uint64_t perms = FACT[B];
        for (uint64_t pi = 0; pi < perms; ++pi) {
            /* unrank the block order */
            uint8_t ord[MAXN];
            unrank(pi, B, ord);
            for (int mask = 0; mask < (1 << B); ++mask) {
                uint8_t p[MAXN];
                for (int t = 0; t < B; ++t) {
                    int blk = ord[t];
                    int a = 2 * blk, b = 2 * blk + 1;
                    if (mask & (1 << t)) { p[2 * t] = (uint8_t)b; p[2 * t + 1] = (uint8_t)a; }
                    else                 { p[2 * t] = (uint8_t)a; p[2 * t + 1] = (uint8_t)b; }
                }
                int d = dist[rank_of(p, n)];
                ++count;
                if (d > worst) { worst = d; memcpy(wit, p, (size_t)n); }
            }
        }
        int bound = 2 * B - 2;
        printf("B=%2d (n=%2d): configs=%d  worst distance to one cyclic run = %d"
               "   bound 2B-2 = %d   %s\n",
               B, n, count, worst, bound, worst <= bound ? "HOLDS" : "*** FAILS ***");
        printf("            worst config:");
        for (int i = 0; i < n; ++i) printf(" %d", wit[i]);
        printf("\n");
        fflush(stdout);
        free(dist);
    }
    return 0;
}
