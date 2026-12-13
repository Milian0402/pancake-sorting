/* Is the residue real, or just an artifact of a short step budget?
 *
 * The split-pair step (reduce Hunter's S by at least 2, paying for its
 * own flips) failed on ~1% of states when limited to 3 flips, and the
 * failures formed one family. This asks whether a longer step closes
 * them: for L = 1..LMAX, over EVERY permutation with S > 0, does a
 * PAYING step of at most L flips exist (potential drop >= L)?
 *
 * If failures vanish at some fixed L, the residue was a budget
 * artifact and the induction step is simply longer than three flips.
 * If they persist as L grows, the residue is structural and the
 * one-flip allowance measured earlier is genuinely needed.
 *
 * Build: cc -O2 -o split_pair_depth_scan src/split_pair_depth_scan.c
 * Run:   ./split_pair_depth_scan <even_n> <max_depth>
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 11

static uint64_t FACT[MAXN + 1];
static int G_N, G_S0, G_BEFORE, G_MAXD;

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
    for (int v = 0; v < n; ++v)
        if (run_of[v] != run_of[(v % 2 == 0) ? v + 1 : v - 1]) ++S;
    return S;
}

static int nu2(const uint8_t *p, int n) {
    int run_of[MAXN], runs;
    runs_of(p, n, run_of, &runs);
    int S = 0;
    for (int v = 0; v < n; ++v)
        if (run_of[v] != run_of[(v % 2 == 0) ? v + 1 : v - 1]) ++S;
    int paired[MAXN];
    memset(paired, 0, sizeof(paired));
    for (int v = 0; v < n; v += 2)
        if (run_of[v] == run_of[v + 1]) paired[run_of[v]] = 1;
    int B = 0;
    for (int r = 0; r < runs; ++r) B += paired[r];
    return 3 * S + 4 * B;
}

/* does a paying step of at most (G_MAXD - depth) more flips exist? */
static int search(uint8_t *p, int depth) {
    if (depth >= G_MAXD) return 0;
    uint8_t q[MAXN];
    int len = depth + 1;
    for (int k = 2; k <= G_N; ++k) {
        memcpy(q, p, (size_t)G_N);
        for (int i = 0; i < k; ++i) q[i] = p[k - 1 - i];
        if (hunter_S(q, G_N) <= G_S0 - 2 && G_BEFORE - nu2(q, G_N) >= 2 * len)
            return 1;
        if (search(q, depth + 1)) return 1;
    }
    return 0;
}

int main(int argc, char **argv) {
    init_fact();
    int n = (argc > 1) ? atoi(argv[1]) : 8;
    int maxd = (argc > 2) ? atoi(argv[2]) : 5;
    if (n > MAXN) n = MAXN;
    G_N = n;

    uint64_t total = FACT[n];
    for (int L = 1; L <= maxd; ++L) {
        G_MAXD = L;
        uint64_t considered = 0, failed = 0;
        int shown = 0;
        for (uint64_t r = 0; r < total; ++r) {
            uint8_t p[MAXN];
            unrank(r, n, p);
            int S = hunter_S(p, n);
            if (S == 0) continue;
            ++considered;
            G_S0 = S;
            G_BEFORE = nu2(p, n);
            if (!search(p, 0)) {
                ++failed;
                if (L >= 4 && shown < 5) {
                    printf("      still failing at L=%d:", L);
                    for (int i = 0; i < n; ++i) printf(" %d", p[i]);
                    printf("   S=%d nu=%.1f\n", S, G_BEFORE / 2.0);
                    ++shown;
                }
            }
        }
        printf("n=%d  step budget L=%d: %llu of %llu states with S>0 have NO paying step"
               "  (%.3f%%)\n", n, L, (unsigned long long)failed,
               (unsigned long long)considered,
               considered ? 100.0 * failed / considered : 0.0);
        fflush(stdout);
    }
    return 0;
}
