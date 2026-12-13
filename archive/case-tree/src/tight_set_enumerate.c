/* RETIRED RUN-BASED MODEL. This classifies tight states for the ordinary
 * |a-b|=1 run proxy, not Hunter's paired cyclic potential. It is retained as
 * historical data only. See notebook/hunter-potential-correction.md and
 * src/summarize_hunter_frontier.py for the corrected classification.
 *
 * Enumerate and classify the proxy tight set.
 *
 * A retired revision of src/exhaust_potential_gap.c reported that the exact
 * optimum satisfies d <= nu + 0.5 for every permutation through n = 12,
 * with the constant flat from n = 7. The permutations that ATTAIN
 * d = nu + 0.5 are the ones that bind the 3/2 route's inequality; every
 * other permutation has slack. Understanding them constructively is the
 * strongest available proof ingredient short of the lemma itself.
 *
 * This enumerates the whole tight set by complete backward BFS and
 * classifies each member by its run-length signature (the multiset of
 * maximal target-consecutive run lengths, descending), so any family
 * structure is visible. Prints signature counts and sample members.
 *
 * Build: cc -O2 -o tight_set_enumerate src/tight_set_enumerate.c
 * Run:   ./tight_set_enumerate <n>
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 11
#define MAXSIG 4096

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

/* run lengths, descending; also returns nu2 = 3S + 4B */
static int runs_of(const uint8_t *p, int n, int *lens) {
    int c = 0, i = 0;
    while (i < n) {
        int j = i;
        while (j + 1 < n && is_adj(p[j + 1], p[j])) ++j;
        lens[c++] = j - i + 1;
        i = j + 1;
    }
    for (int a = 0; a < c; ++a)
        for (int b = a + 1; b < c; ++b)
            if (lens[b] > lens[a]) { int t = lens[a]; lens[a] = lens[b]; lens[b] = t; }
    return c;
}

static int nu2_from(const int *lens, int c) {
    int S = 0, B = 0;
    for (int i = 0; i < c; ++i) { if (lens[i] == 1) ++S; else ++B; }
    return 3 * S + 4 * B;
}

/* all runs descending in value? (a "reversed-run" instance) */
static int all_runs_descending(const uint8_t *p, int n) {
    int i = 0, saw_multi = 0;
    while (i < n) {
        int j = i;
        while (j + 1 < n && is_adj(p[j + 1], p[j])) ++j;
        if (j > i) {
            saw_multi = 1;
            if (p[j] > p[i]) return 0;       /* ascending run found */
        }
        i = j + 1;
    }
    return saw_multi;
}

int main(int argc, char **argv) {
    init_fact();
    int n = (argc > 1) ? atoi(argv[1]) : 9;
    if (n > MAXN) n = MAXN;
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

    /* collect tight members: 2d - nu2 == 1 */
    char sigs[MAXSIG][64];
    int sigcount[MAXSIG];
    uint64_t sigwit[MAXSIG];
    int nsig = 0, tight = 0, desc = 0;

    for (uint64_t r = 0; r < total; ++r) {
        uint8_t p[MAXN];
        unrank(r, n, p);
        int lens[MAXN];
        int c = runs_of(p, n, lens);
        int nu2 = nu2_from(lens, c);
        if (2 * dist[r] - nu2 != 1) continue;
        ++tight;
        if (all_runs_descending(p, n)) ++desc;
        printf("MEMBER");
        for (int i2 = 0; i2 < n; ++i2) printf(" %d", p[i2]);
        printf("  d=%d\n", dist[r]);
        char sig[64] = {0};
        int off = 0;
        for (int i = 0; i < c; ++i)
            off += snprintf(sig + off, sizeof(sig) - (size_t)off, "%d%s",
                            lens[i], i + 1 < c ? "." : "");
        int found = -1;
        for (int i = 0; i < nsig; ++i) if (!strcmp(sigs[i], sig)) { found = i; break; }
        if (found < 0 && nsig < MAXSIG) {
            found = nsig++;
            strcpy(sigs[found], sig);
            sigcount[found] = 0;
            sigwit[found] = r;
        }
        if (found >= 0) ++sigcount[found];
    }

    printf("n=%d: tight set (d = nu + 0.5) has %d members out of %llu"
           "  (%.4f%%);  all-runs-descending: %d (%.1f%%)\n",
           n, tight, (unsigned long long)total, 100.0 * tight / (double)total,
           desc, tight ? 100.0 * desc / tight : 0.0);
    /* sort signatures by count, descending */
    for (int a = 0; a < nsig; ++a)
        for (int b = a + 1; b < nsig; ++b)
            if (sigcount[b] > sigcount[a]) {
                int t = sigcount[a]; sigcount[a] = sigcount[b]; sigcount[b] = t;
                char tmp[64]; strcpy(tmp, sigs[a]); strcpy(sigs[a], sigs[b]); strcpy(sigs[b], tmp);
                uint64_t w = sigwit[a]; sigwit[a] = sigwit[b]; sigwit[b] = w;
            }
    printf("  run-length signatures (%d distinct):\n", nsig);
    for (int i = 0; i < nsig && i < 12; ++i) {
        uint8_t w[MAXN];
        unrank(sigwit[i], n, w);
        printf("    %-16s count=%5d   example:", sigs[i], sigcount[i]);
        for (int j = 0; j < n; ++j) printf(" %d", w[j]);
        printf("   d=%d\n", dist[sigwit[i]]);
    }
    free(dist);
    return 0;
}
