/* Which MIXED states run closest to Hunter's budget?
 *
 * The route's binding cases turned out to be the all-block (S = 0)
 * states, which are already proved. The open phase is the MIXED one:
 * states with both free pancakes and paired blocks. This finds, among
 * mixed states only, those with the least slack under nu_hunter, and
 * classifies their shapes, so the open lemma has a concrete worst case
 * to aim at. Derived from potential_definitions_check.c.
 *
 * src/exhaust_potential_gap.c verified `d <= nu + 0.5` for every
 * permutation through n = 12, using
 *
 *     nu_runs = 1.5 * (number of SINGLETON runs) + 2 * (number of runs
 *               of length >= 2).
 *
 * But Hunter's potential, the one the 3/2 route actually uses, is
 *
 *     nu_hunter = 1.5 * (number of FREE PANCAKES) + 2 * (number of
 *                 nontrivial PAIRED blocks),
 *
 * where n is even, the pairs are (0,1), (2,3), ..., a pancake is FREE
 * when its partner is not in the same maximal target-consecutive run,
 * and a run counts as a paired block when it contains at least one
 * complete partner pair. These are not the same function: a run of
 * length >= 2 that contains no complete partner pair is a block for
 * nu_runs and not for nu_hunter, and a pancake sitting inside a long
 * run is never a singleton but IS free whenever its partner sits
 * elsewhere.
 *
 * This program computes both over every permutation, reports
 *
 *     M_runs(n)   = max (2d - 3*S_runs   - 4*B_runs)
 *     M_hunter(n) = max (2d - 3*S_hunter - 4*B_hunter)
 *
 * and the envelope check max(nu) <= 1.5n for each. If M_hunter exceeds
 * M_runs then the earlier exhaustive result does not say what it was
 * taken to say about the route.
 *
 * Build: cc -O2 -o potential_definitions_check src/potential_definitions_check.c
 * Run:   ./potential_definitions_check <max_even_n>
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
        r += (uint64_t)(v - __builtin_popcount(below)) * FACT[n - 1 - i];
        seen |= (uint16_t)(1u << v);
    }
    return r;
}

static int is_adj(int a, int b) { int d = a - b; return d == 1 || d == -1; }

/* nu_runs doubled: 3 * singleton runs + 4 * longer runs */
static int nu_runs2(const uint8_t *p, int n) {
    int S = 0, B = 0, i = 0;
    while (i < n) {
        int j = i;
        while (j + 1 < n && is_adj(p[j + 1], p[j])) ++j;
        if (j == i) ++S; else ++B;
        i = j + 1;
    }
    return 3 * S + 4 * B;
}

/* nu_hunter doubled: 3 * free pancakes + 4 * paired blocks */
static int hunter_S(const uint8_t *p, int n);
static int hunter_B(const uint8_t *p, int n);

static int nu_hunter2(const uint8_t *p, int n) {
    int run_of[MAXN];
    int runs = 0, i = 0;
    while (i < n) {
        int j = i;
        while (j + 1 < n && is_adj(p[j + 1], p[j])) ++j;
        for (int k = i; k <= j; ++k) run_of[p[k]] = runs;
        ++runs;
        i = j + 1;
    }
    int S = 0;
    for (int v = 0; v < n; ++v) {
        int partner = (v % 2 == 0) ? v + 1 : v - 1;
        if (run_of[v] != run_of[partner]) ++S;
    }
    /* a run is a paired block when it holds at least one whole pair */
    int paired[MAXN];
    memset(paired, 0, sizeof(paired));
    for (int v = 0; v < n; v += 2)
        if (run_of[v] == run_of[v + 1]) paired[run_of[v]] = 1;
    int B = 0;
    for (int r = 0; r < runs; ++r) B += paired[r];
    return 3 * S + 4 * B;
}

static int hunter_S(const uint8_t *p, int n) {
    int run_of[MAXN], runs = 0, i = 0;
    while (i < n) {
        int j = i;
        while (j + 1 < n && is_adj(p[j + 1], p[j])) ++j;
        for (int k = i; k <= j; ++k) run_of[p[k]] = runs;
        ++runs; i = j + 1;
    }
    int S = 0;
    for (int v = 0; v < n; ++v) {
        int partner = (v % 2 == 0) ? v + 1 : v - 1;
        if (run_of[v] != run_of[partner]) ++S;
    }
    return S;
}

static int hunter_B(const uint8_t *p, int n) {
    int run_of[MAXN], runs = 0, i = 0;
    while (i < n) {
        int j = i;
        while (j + 1 < n && is_adj(p[j + 1], p[j])) ++j;
        for (int k = i; k <= j; ++k) run_of[p[k]] = runs;
        ++runs; i = j + 1;
    }
    int paired[MAXN]; memset(paired, 0, sizeof(paired));
    for (int v = 0; v < n; v += 2)
        if (run_of[v] == run_of[v + 1]) paired[run_of[v]] = 1;
    int B = 0;
    for (int r = 0; r < runs; ++r) B += paired[r];
    return B;
}

int main(int argc, char **argv) {
    init_fact();
    int max_n = (argc > 1) ? atoi(argv[1]) : 10;
    if (max_n > MAXN) max_n = MAXN;

    for (int n = 4; n <= max_n; n += 2) {
        uint64_t total = FACT[n];
        uint8_t *dist = malloc(total);
        if (!dist) { fprintf(stderr, "alloc failed\n"); return 2; }
        memset(dist, 0xFF, total);
        uint8_t id[MAXN];
        for (int i = 0; i < n; ++i) id[i] = (uint8_t)i;
        dist[rank_of(id, n)] = 0;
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

        int Mmix = -1000; uint64_t nmix = 0;
        for (uint64_t r = 0; r < total; ++r) {
            uint8_t p[MAXN]; unrank(r, n, p);
            if (hunter_S(p, n) == 0 || hunter_B(p, n) == 0) continue;
            ++nmix;
            int g = 2 * dist[r] - nu_hunter2(p, n);
            if (g > Mmix) Mmix = g;
        }
        printf("n=%2d  mixed states=%llu   least slack among mixed:"
               " max(2d - nu_hunter2) = %d  (d = nu %+0.1f)\n",
               n, (unsigned long long)nmix, Mmix, Mmix / 2.0);
        int shown = 0, alldesc = 0, tot2 = 0;
        for (uint64_t r = 0; r < total; ++r) {
            uint8_t p[MAXN]; unrank(r, n, p);
            int S = hunter_S(p, n), B = hunter_B(p, n);
            if (S == 0 || B == 0) continue;
            if (2 * dist[r] - nu_hunter2(p, n) != Mmix) continue;
            ++tot2;
            int i2 = 0, ad = 1, multi = 0;
            while (i2 < n) {
                int j2 = i2;
                while (j2 + 1 < n && is_adj(p[j2 + 1], p[j2])) ++j2;
                if (j2 > i2) { multi = 1; if (p[j2] > p[i2]) ad = 0; }
                i2 = j2 + 1;
            }
            if (multi && ad) ++alldesc;
            if (shown < 10) {
                printf("      MIX");
                for (int k = 0; k < n; ++k) printf(" %d", p[k]);
                printf("   S=%d B=%d nu=%.1f d=%d\n", S, B,
                       nu_hunter2(p, n) / 2.0, dist[r]);
                ++shown;
            }
        }
        printf("      worst mixed members: %d   all-runs-descending: %d\n",
               tot2, alldesc);
        int Mruns = -1000, Mhunt = -1000, maxr = 0, maxh = 0;
        uint64_t whunt = 0;
        for (uint64_t r = 0; r < total; ++r) {
            uint8_t p[MAXN];
            unrank(r, n, p);
            int d = dist[r];
            int a = 2 * d - nu_runs2(p, n);
            int b = 2 * d - nu_hunter2(p, n);
            if (a > Mruns) Mruns = a;
            if (b > Mhunt) { Mhunt = b; whunt = r; }
            if (nu_runs2(p, n) > maxr) maxr = nu_runs2(p, n);
            if (nu_hunter2(p, n) > maxh) maxh = nu_hunter2(p, n);
        }
        uint8_t w[MAXN];
        unrank(whunt, n, w);
        printf("n=%2d  M_runs=%3d (d <= nu_runs + %.1f)   "
               "M_hunter=%3d (d <= nu_hunter + %.1f)\n",
               n, Mruns, Mruns / 2.0, Mhunt, Mhunt / 2.0);
        printf("      envelope: max nu_runs=%.1f  max nu_hunter=%.1f   "
               "1.5n=%.1f   worst-hunter:", maxr / 2.0, maxh / 2.0, 1.5 * n);
        for (int i = 0; i < n; ++i) printf(" %d", w[i]);
        printf("  d=%d\n", dist[whunt]);
        fflush(stdout);
        free(dist);
    }
    return 0;
}
