/* RETIRED RUN-BASED MODEL. Preserved only to reproduce the historical search.
 * Its S/B counts are ordinary |a-b|=1 runs, not Hunter's paired cyclic
 * equivalence. Do not use its potential claims for the 3/2 route; see
 * notebook/hunter-potential-correction.md and src/hunter_potential.py.
 *
 * Historical question: does a simple uniform strategy attain the proxy
 * inequality?
 *
 * A retired revision of src/exhaust_potential_gap.c reported that
 * the exact optimum satisfies d <= nu + 0.5 for every permutation
 * through n = 12, where nu = 1.5 S + 2 B. But optimal play is not a
 * strategy. The route needs a constructive schedule, so the question
 * that matters is whether a fixed, simple player achieves
 *
 *     flips(pi) <= nu(pi) + O(1)
 *
 * for every pi. This runs the greedy player of
 * src/census_discharge_play.py (ported faithfully) over EVERY
 * permutation and reports
 *
 *   C(n) = max over pi of (2*flips - 3S - 4B)   [<= 2c means flips <= nu + c]
 *   E(n) = max over pi of (flips - d)           [excess over optimal play]
 *
 * A bounded C(n) is constructive evidence for the route. A growing
 * C(n) localizes exactly where a simple strategy is not enough, which
 * is what the discharge lemma would have to repair.
 *
 * Build: cc -O2 -o constructive_gap src/constructive_gap.c
 * Run:   ./constructive_gap <max_n>
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 11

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
        int smaller = v - __builtin_popcount(below);
        r += (uint64_t)smaller * FACT[n - 1 - i];
        seen |= (uint16_t)(1u << v);
    }
    return r;
}

static int is_adj(int a, int b) { int d = a - b; return d == 1 || d == -1; }

static int nu2_of(const uint8_t *p, int n) {
    int S = 0, B = 0, i = 0;
    while (i < n) {
        int j = i;
        while (j + 1 < n && is_adj(p[j + 1], p[j])) ++j;
        if (j - i + 1 == 1) ++S; else ++B;
        i = j + 1;
    }
    return 3 * S + 4 * B;
}

static int adjacencies(const uint8_t *p, int n) {
    int a = 0;
    for (int i = 0; i + 1 < n; ++i) if (is_adj(p[i], p[i + 1])) ++a;
    return a;
}

static void do_flip(uint8_t *p, int k) {
    for (int i = 0, j = k - 1; i < j; ++i, --j) {
        uint8_t t = p[i]; p[i] = p[j]; p[j] = t;
    }
}

/* faithful port of the greedy player; returns flips, -1 on guard trip */
static int play(const uint8_t *start, int n) {
    uint8_t p[MAXN];
    memcpy(p, start, (size_t)n);
    int pos[MAXN];
    int flips = 0;

    while (adjacencies(p, n) < n - 1) {
        if (flips > 6 * n) return -1;
        for (int i = 0; i < n; ++i) pos[p[i]] = i;
        int t = p[0];

        /* one-flip surplus merge */
        int best_p = -1;
        for (int s = 0; s < 2; ++s) {
            int u = s ? t + 1 : t - 1;
            if (u < 0 || u >= n) continue;
            int q = pos[u];
            if (q < 2) continue;
            int created = is_adj(p[0], p[q]);
            int destroyed = is_adj(p[q - 1], p[q]);
            if (created - destroyed == 1) {
                if (best_p < 0 || q < best_p) best_p = q;
            }
        }
        if (best_p > 0) { do_flip(p, best_p); ++flips; continue; }

        /* two-flip: reposition then merge, evaluated in O(1) */
        int bnet = 0, bk = -1, bp = -1;
        for (int k = 2; k <= n; ++k) {
            int net_first = 0;
            if (k < n) net_first = is_adj(p[0], p[k]) - is_adj(p[k - 1], p[k]);
            int head = p[k - 1];
            for (int s = 0; s < 2; ++s) {
                int u = s ? head + 1 : head - 1;
                if (u < 0 || u >= n) continue;
                int pu = pos[u];
                int q = (pu < k) ? (k - 1 - pu) : pu;
                if (q < 2) continue;
                int at_q  = (q < k)     ? p[k - 1 - q]     : p[q];
                int at_q1 = (q - 1 < k) ? p[k - 1 - (q-1)] : p[q - 1];
                int net = net_first + (is_adj(head, at_q) - is_adj(at_q1, at_q));
                if (net >= 1) {
                    if (bk < 0 || net > bnet || (net == bnet && (k < bk || (k == bk && q < bp)))) {
                        bnet = net; bk = k; bp = q;
                    }
                }
            }
        }
        if (bk > 0) { do_flip(p, bk); do_flip(p, bp); flips += 2; continue; }

        /* stuck: classical placement step */
        int j = -1;
        for (int i = n - 1; i >= 0; --i) if (p[i] != i) { j = i; break; }
        if (j < 0) break;
        int q = 0;
        for (int i = 0; i < n; ++i) if (p[i] == j) { q = i; break; }
        if (q != 0) { do_flip(p, q + 1); ++flips; }
        do_flip(p, j + 1); ++flips;
    }
    if (p[0] != 0) { do_flip(p, n); ++flips; }
    for (int i = 0; i < n; ++i) if (p[i] != i) return -2;   /* did not sort */
    return flips;
}

int main(int argc, char **argv) {
    init_fact();
    int max_n = (argc > 1) ? atoi(argv[1]) : 10;
    if (max_n > MAXN) max_n = MAXN;

    for (int n = 4; n <= max_n; ++n) {
        uint64_t total = FACT[n];
        uint8_t *dist = malloc(total);
        if (!dist) { fprintf(stderr, "alloc failed n=%d\n", n); return 2; }
        memset(dist, 0xFF, total);
        uint8_t id[MAXN];
        for (int i = 0; i < n; ++i) id[i] = (uint8_t)i;
        dist[rank_of(id, n)] = 0;
        int level = 0; uint64_t seen = 1;
        while (seen < total) {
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
            seen += added; ++level;
        }

        int Cmax = -1000, Emax = -1000, fails = 0;
        uint64_t cwit = 0, ewit = 0;
        for (uint64_t r = 0; r < total; ++r) {
            uint8_t p[MAXN];
            unrank(r, n, p);
            int fl = play(p, n);
            if (fl < 0) { ++fails; continue; }
            int C = 2 * fl - nu2_of(p, n);
            int E = fl - dist[r];
            if (C > Cmax) { Cmax = C; cwit = r; }
            if (E > Emax) { Emax = E; ewit = r; }
        }
        uint8_t cw[MAXN], ew[MAXN];
        unrank(cwit, n, cw); unrank(ewit, n, ew);
        printf("n=%2d  C(n)=%3d (flips <= nu + %.1f)  E(n)=%2d  player-failures=%d\n",
               n, Cmax, Cmax / 2.0, Emax, fails);
        printf("      worst-C:");
        for (int i = 0; i < n; ++i) printf(" %d", cw[i]);
        printf("   worst-E:");
        for (int i = 0; i < n; ++i) printf(" %d", ew[i]);
        printf("\n");
        fflush(stdout);
        free(dist);
    }
    return 0;
}
