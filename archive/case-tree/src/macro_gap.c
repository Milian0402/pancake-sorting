/* RETIRED RUN-BASED MODEL. The potential below counts ordinary |a-b|=1 runs,
 * not Hunter's paired cyclic equivalence. Results are historical proxy-model
 * measurements only; see notebook/hunter-potential-correction.md.
 *
 * A well-founded version of the maneuver the optimum uses.
 *
 * The naive lookahead (src/lookahead_gap.c) cycled because it scored
 * single flips and every move looked alike on ladder states. The fix is
 * not a tie-break hack but a change of unit: plan a whole MACRO, a flip
 * sequence of length <= D that ENDS in a strict potential drop, and
 * commit to it. Then nu = 1.5S + 2B strictly decreases once per macro,
 * so termination is automatic (nu is a bounded positive quantity), and
 * null setup flips are allowed inside a macro exactly when they buy a
 * cascade. This is the batching idea as a scheduling rule.
 *
 * Among macros, pick the best potential drop per flip; ties go to the
 * shorter macro, then to the lexicographically smaller flip sequence.
 *
 * Reports, over EVERY permutation:
 *   C(n) = max (2*flips - 3S - 4B)   [<= 2c means flips <= nu + c]
 *   failures = permutations with no macro of depth <= D (should be 0)
 *
 * A flat C(n) with zero failures is a CANDIDATE STRATEGY measured on
 * small n. It is not a proof and not a record claim.
 *
 * Build: cc -O2 -o macro_gap src/macro_gap.c
 * Run:   ./macro_gap <max_n> [depth]
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 20
#define MAXD 7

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

static int one_run(const uint8_t *p, int n) {
    for (int i = 0; i + 1 < n; ++i) if (!is_adj(p[i], p[i + 1])) return 0;
    return 1;
}

static void do_flip(uint8_t *p, int k) {
    for (int i = 0, j = k - 1; i < j; ++i, --j) {
        uint8_t t = p[i]; p[i] = p[j]; p[j] = t;
    }
}

/* best macro search state */
static int g_n, g_start_nu2, g_maxd;
static int g_best_len, g_best_drop;
static int g_best_seq[MAXD], g_cur_seq[MAXD];

/* strictly better drop-per-flip; ties: shorter, then lexicographic */
static int better(int drop, int len) {
    if (g_best_len == 0) return 1;
    long a = (long)drop * (long)g_best_len;
    long b = (long)g_best_drop * (long)len;
    if (a != b) return a > b;
    if (len != g_best_len) return len < g_best_len;
    for (int i = 0; i < len; ++i) {
        if (g_cur_seq[i] != g_best_seq[i]) return g_cur_seq[i] < g_best_seq[i];
    }
    return 0;
}

static void search(uint8_t *p, int depth) {
    if (depth == g_maxd) return;
    uint8_t q[MAXN];
    for (int k = 2; k <= g_n; ++k) {
        memcpy(q, p, (size_t)g_n);
        do_flip(q, k);
        g_cur_seq[depth] = k;
        int len = depth + 1;
        int drop = g_start_nu2 - nu2_of(q, g_n);
        if (drop > 0 && better(drop, len)) {
            g_best_drop = drop; g_best_len = len;
            memcpy(g_best_seq, g_cur_seq, sizeof(int) * (size_t)len);
        }
        search(q, depth + 1);
    }
}

/* returns flips, -1 if no macro exists within depth */
static int play_macro(const uint8_t *start, int n, int maxd) {
    uint8_t p[MAXN];
    memcpy(p, start, (size_t)n);
    int flips = 0;
    while (!sorted_p(p, n)) {
        if (one_run(p, n)) { do_flip(p, n); ++flips; continue; }
        g_n = n; g_maxd = maxd; g_start_nu2 = nu2_of(p, n);
        g_best_len = 0; g_best_drop = 0;
        search(p, 0);
        if (g_best_len == 0) return -1;
        for (int i = 0; i < g_best_len; ++i) do_flip(p, g_best_seq[i]);
        flips += g_best_len;
    }
    return flips;
}

int main(int argc, char **argv) {
    init_fact();
    int max_n = (argc > 1) ? atoi(argv[1]) : 9;
    int depth = (argc > 2) ? atoi(argv[2]) : 3;
    if (max_n > MAXN) max_n = MAXN;
    if (depth > MAXD) depth = MAXD;

    printf("macro planner, depth=%d\n", depth);
    if (argc > 3 && strcmp(argv[3], "ladder") == 0) {
        /* anti-oriented domino ladder only: pairs formed, alternating */
        for (int n = 4; n <= max_n; n += 2) {
            uint8_t p[MAXN];
            for (int t = 0; t < n / 2; ++t) {
                int a = 2 * t, b = 2 * t + 1;
                (void)a;
                p[2*t] = (uint8_t)b; p[2*t+1] = (uint8_t)a;   /* every pair reversed */
            }
            int fl = play_macro(p, n, depth);
            int nu2 = nu2_of(p, n);
            if (fl < 0) printf("  ladder n=%2d: NO MACRO within depth\n", n);
            else printf("  ladder n=%2d: flips=%2d  nu=%.1f  C=%d (flips <= nu + %.1f)\n",
                        n, fl, nu2 / 2.0, 2 * fl - nu2, (2 * fl - nu2) / 2.0);
            fflush(stdout);
        }
        return 0;
    }
    for (int n = 4; n <= max_n; ++n) {
        uint64_t total = FACT[n];
        int Cmax = -1000, fails = 0;
        uint64_t cwit = 0;
        for (uint64_t r = 0; r < total; ++r) {
            uint8_t p[MAXN];
            unrank(r, n, p);
            int fl = play_macro(p, n, depth);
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
