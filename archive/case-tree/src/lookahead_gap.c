/* RETIRED RUN-BASED MODEL. The potential below counts ordinary |a-b|=1 runs,
 * not Hunter's paired cyclic equivalence. Results are historical proxy-model
 * measurements only; see notebook/hunter-potential-correction.md.
 *
 * Does the maneuver the optimum uses close the proxy constructive gap?
 *
 * Diffing optimal against greedy play (src/diff_optimal_vs_greedy.py)
 * on the worst-C witnesses showed one difference: the optimum spends
 * null-progress SETUP flips (nu unchanged) to arrange a terminal
 * cascade of block-block merges worth 2.0 each, while the greedy
 * player takes immediate singleton attachments worth 1.5, then gets
 * stuck and pays a classical fallback that can lose potential.
 *
 * That is exactly the batching idea. This tests it as a rule: a player
 * with depth-D lookahead that maximizes total potential drop per flip,
 * so it will accept a null flip when it unlocks a cascade. Reported the
 * same way as src/constructive_gap.c:
 *
 *   C(n) = max over pi of (2*flips - 3S - 4B)  [<= 2c means flips <= nu + c]
 *
 * If C(n) flattens where the greedy player's grew (-1,0,2,2,2,5,6,7 at
 * n = 4..11), the maneuver is the missing ingredient. That would be a
 * candidate strategy, NOT a proof and NOT a record claim.
 *
 * Build: cc -O2 -o lookahead_gap src/lookahead_gap.c
 * Run:   ./lookahead_gap <max_n> [depth]
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 10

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

static int sorted_p(const uint8_t *p, int n) {
    for (int i = 0; i < n; ++i) if (p[i] != i) return 0;
    return 1;
}

static void do_flip(uint8_t *p, int k) {
    for (int i = 0, j = k - 1; i < j; ++i, --j) {
        uint8_t t = p[i]; p[i] = p[j]; p[j] = t;
    }
}

/* best (lowest) nu2 reachable within `depth` flips; ties do not matter */
static int best_nu2(uint8_t *p, int n, int depth) {
    int best = nu2_of(p, n);
    if (depth == 0) return best;
    uint8_t q[MAXN];
    for (int k = 2; k <= n; ++k) {
        memcpy(q, p, (size_t)n);
        do_flip(q, k);
        int v = best_nu2(q, n, depth - 1);
        if (v < best) best = v;
    }
    return best;
}

/* lookahead player: pick the flip whose depth-D continuation gives the
 * greatest total potential drop per flip. Returns flips, -1 on guard. */
static int play_lookahead(const uint8_t *start, int n, int depth) {
    uint8_t p[MAXN], q[MAXN];
    memcpy(p, start, (size_t)n);
    int flips = 0;
    while (!sorted_p(p, n)) {
        if (flips > 6 * n) return -1;
        int now = nu2_of(p, n);
        int bk = -1;
        long bestscore = -1;              /* scaled drop-per-flip */
        for (int k = 2; k <= n; ++k) {
            memcpy(q, p, (size_t)n);
            do_flip(q, k);
            if (sorted_p(q, n)) { bk = k; bestscore = 1L << 40; break; }
            int reach = best_nu2(q, n, depth - 1);
            long score = (long)(now - reach) * 1000L / (long)depth;
            if (score > bestscore || (score == bestscore && bk > 0 && k < bk)) {
                bestscore = score; bk = k;
            }
        }
        if (bk < 0) return -1;
        do_flip(p, bk);
        ++flips;
    }
    return flips;
}

int main(int argc, char **argv) {
    init_fact();
    int max_n = (argc > 1) ? atoi(argv[1]) : 9;
    int depth = (argc > 2) ? atoi(argv[2]) : 3;
    if (max_n > MAXN) max_n = MAXN;

    printf("lookahead depth=%d\n", depth);
    for (int n = 4; n <= max_n; ++n) {
        uint64_t total = FACT[n];
        int Cmax = -1000, fails = 0;
        uint64_t cwit = 0;
        for (uint64_t r = 0; r < total; ++r) {
            uint8_t p[MAXN];
            unrank(r, n, p);
            int fl = play_lookahead(p, n, depth);
            if (fl < 0) { ++fails; continue; }
            int C = 2 * fl - nu2_of(p, n);
            if (C > Cmax) { Cmax = C; cwit = r; }
        }
        uint8_t cw[MAXN];
        unrank(cwit, n, cw);
        printf("n=%2d  C(n)=%3d (flips <= nu + %.1f)  failures=%d   worst:",
               n, Cmax, Cmax / 2.0, fails);
        for (int i = 0; i < n; ++i) printf(" %d", cw[i]);
        printf("\n");
        fflush(stdout);
    }
    return 0;
}
