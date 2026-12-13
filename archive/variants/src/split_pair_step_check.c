/* Does the split-pair induction step pay?
 *
 * The mixed phase measured out as follows: all-block (S = 0) states are
 * where Hunter's inequality binds, and that phase is proved; mixed
 * states carry a uniform one-flip slack, and the hardest ones are
 * all-block configurations with exactly one partner pair split across
 * two runs. That suggests an induction on the number of split pairs
 * with the all-block lemma as the base case.
 *
 * This tests the induction step in its sharpest form:
 *
 *   from any state with S > 0, is there a SINGLE prefix flip that
 *   reduces S by at least 2 (forming a split pair) while dropping
 *   nu = 1.5*S + 2*B by at least 1?
 *
 * A flip costs 1, so a drop of at least 1 means the step pays for
 * itself and the induction carries the budget down to the all-block
 * base case. Checked over EVERY permutation at even n.
 *
 * Reports how many states fail, with examples, and separately for the
 * S = 2 states (exactly one split pair), which are the hardest mixed
 * configurations.
 *
 * Build: cc -O2 -o split_pair_step_check src/split_pair_step_check.c
 * Run:   ./split_pair_step_check <max_even_n>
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

static int is_adj(int a, int b) { int d = a - b; return d == 1 || d == -1; }

static void runs_of(const uint8_t *p, int n, int *run_of, int *nruns) {
    int runs = 0, i = 0;
    while (i < n) {
        int j = i;
        while (j + 1 < n && is_adj(p[j + 1], p[j])) ++j;
        for (int k = i; k <= j; ++k) run_of[p[k]] = runs;
        ++runs;
        i = j + 1;
    }
    *nruns = runs;
}

static int hunter_S(const uint8_t *p, int n) {
    int run_of[MAXN], runs;
    runs_of(p, n, run_of, &runs);
    int S = 0;
    for (int v = 0; v < n; ++v) {
        int partner = (v % 2 == 0) ? v + 1 : v - 1;
        if (run_of[v] != run_of[partner]) ++S;
    }
    return S;
}

/* nu doubled: 3*S + 4*B */
static int nu2(const uint8_t *p, int n) {
    int run_of[MAXN], runs;
    runs_of(p, n, run_of, &runs);
    int S = 0;
    for (int v = 0; v < n; ++v) {
        int partner = (v % 2 == 0) ? v + 1 : v - 1;
        if (run_of[v] != run_of[partner]) ++S;
    }
    int paired[MAXN];
    memset(paired, 0, sizeof(paired));
    for (int v = 0; v < n; v += 2)
        if (run_of[v] == run_of[v + 1]) paired[run_of[v]] = 1;
    int B = 0;
    for (int r = 0; r < runs; ++r) B += paired[r];
    return 3 * S + 4 * B;
}

int main(int argc, char **argv) {
    init_fact();
    int max_n = (argc > 1) ? atoi(argv[1]) : 10;
    if (max_n > MAXN) max_n = MAXN;

    for (int n = 4; n <= max_n; n += 2) {
        uint64_t total = FACT[n];
        uint64_t considered = 0, failed = 0, s2 = 0, s2_failed = 0;
        int shown = 0;
        for (uint64_t r = 0; r < total; ++r) {
            uint8_t p[MAXN], q[MAXN];
            unrank(r, n, p);
            int S = hunter_S(p, n);
            if (S == 0) continue;
            ++considered;
            if (S == 2) ++s2;
            int before = nu2(p, n);
            int ok = 0;
            for (int k = 2; k <= n && !ok; ++k) {
                for (int i = 0; i < n; ++i) q[i] = p[i];
                for (int i = 0; i < k; ++i) q[i] = p[k - 1 - i];
                if (hunter_S(q, n) > S - 2) continue;      /* pair not formed */
                if (before - nu2(q, n) >= 2) ok = 1;       /* nu drops >= 1 */
            }
            if (!ok) {
                ++failed;
                if (S == 2) ++s2_failed;
                if (shown < 6) {
                    printf("      FAIL");
                    for (int i = 0; i < n; ++i) printf(" %d", p[i]);
                    printf("   S=%d nu=%.1f\n", S, before / 2.0);
                    ++shown;
                }
            }
        }
        printf("n=%2d  states with S>0: %llu   step fails: %llu (%.3f%%)"
               "   |   S=2 states: %llu, fails: %llu\n",
               n, (unsigned long long)considered, (unsigned long long)failed,
               considered ? 100.0 * failed / considered : 0.0,
               (unsigned long long)s2, (unsigned long long)s2_failed);
        fflush(stdout);
    }
    return 0;
}
