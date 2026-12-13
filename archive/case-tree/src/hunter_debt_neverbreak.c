// Minimal Hunter-debt needed to sort every permutation, prefix reversals only.
//
// nu(pi) = 3F + 2B  (F = free partner pairs, B = partner-covered cyclic runs), pairs (2k,2k+1).
// Along a sorting path the debt after each flip is  d' = d + 1 - (nu(pi) - nu(pi')).
// A state pi has debt-cap c if a path to a one-run terminal exists with every prefix debt <= c
// and final debt <= 0 (i.e. total flips <= nu(pi) - nu(terminal) = nu(pi) - 2).
// Surplus below -SURP is clamped to -SURP, which only weakens the controller, so the reported
// caps are upper bounds on the true minimal caps.
//
// Reverse fixpoint over nodes (rank, d): winning(term, d<=0) = 1; winning(pi, d) = 1 iff some
// flip leads to a winning (pi', d') with d' <= c.  Iterate until stable, for c = 0, 1, ...
// Build: cc -O3 -std=c11 hunter_debt.c -o hunter_debt ; run: ./hunter_debt <even n <= 12> <maxcap>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX_N 12
#define SURP 6
#ifndef NEVER_BREAK
#define NEVER_BREAK 0
#endif
static int n;
static uint32_t fact[MAX_N + 1];

static void unrank(uint32_t r, uint8_t *p) {
    uint8_t avail[MAX_N];
    for (int i = 0; i < n; ++i) avail[i] = (uint8_t)i;
    int m = n;
    for (int i = 0; i < n; ++i) {
        uint32_t place = fact[n - 1 - i];
        int digit = (int)(r / place);
        r %= place;
        p[i] = avail[digit];
        for (int j = digit; j < m - 1; ++j) avail[j] = avail[j + 1];
        --m;
    }
}
static uint32_t rank_of(const uint8_t *p) {
    uint32_t r = 0;
    uint8_t seen[MAX_N] = {0};
    for (int i = 0; i < n; ++i) {
        int digit = 0;
        for (int v = 0; v < p[i]; ++v) if (!seen[v]) ++digit;
        seen[p[i]] = 1;
        r += (uint32_t)digit * fact[n - 1 - i];
    }
    return r;
}
static int adj(int a, int b) { int d = (a - b + n) % n; return d == 1 || d == n - 1; }
// nu*2 to stay integral: 2*nu = 3*S + 4*B  where S = free values (=2F).
static int nu2_of(const uint8_t *p) {
    int run_of[MAX_N];
    int runs = 0;
    run_of[0] = runs;
    for (int i = 1; i < n; ++i) {
        if (!adj(p[i - 1], p[i])) ++runs;
        run_of[i] = runs;
    }
    // cyclic wrap: last and first adjacent values -> same run (only matters for terminal detection)
    int pos[MAX_N];
    for (int i = 0; i < n; ++i) pos[p[i]] = i;
    int S = 0;
    int covered[MAX_N] = {0};
    for (int v = 0; v < n; ++v) {
        int partner = v ^ 1;
        if (run_of[pos[v]] == run_of[pos[partner]]) covered[run_of[pos[v]]] = 1;
        else ++S;
    }
    int B = 0;
    for (int r = 0; r <= runs; ++r) B += covered[r];
    return 3 * S + 4 * B;
}
static int is_terminal(const uint8_t *p) {
    for (int i = 1; i < n; ++i) if (!adj(p[i - 1], p[i])) return 0;
    return 1;
}

int main(int argc, char **argv) {
    n = atoi(argv[1]);
    int maxcap = argc > 2 ? atoi(argv[2]) : 6;
    if (n < 4 || n > MAX_N || n % 2) { fprintf(stderr, "n even in [4,12]\n"); return 2; }
    fact[0] = 1;
    for (int i = 1; i <= n; ++i) fact[i] = fact[i - 1] * (uint32_t)i;
    uint32_t total = fact[n];
    uint8_t *nu2 = malloc(total);
    uint8_t *term = malloc(total);
    uint8_t perm[MAX_N];
    for (uint32_t r = 0; r < total; ++r) { unrank(r, perm); nu2[r] = (uint8_t)nu2_of(perm); term[r] = (uint8_t)is_terminal(perm); }
    // debt levels d in [-SURP, maxcap]; index = d + SURP
    int L = maxcap + SURP + 1;
    uint8_t *win = calloc((size_t)total * L, 1);
    uint8_t *cap = malloc(total); memset(cap, 255, total);
    for (int c = 0; c <= maxcap; ++c) {
        // initialize: terminals winning at d <= 0
        memset(win, 0, (size_t)total * L);
        for (uint32_t r = 0; r < total; ++r) if (term[r]) for (int d = -SURP; d <= 0; ++d) win[(size_t)r * L + (d + SURP)] = 1;
        int changed = 1, rounds = 0;
        while (changed) {
            changed = 0; ++rounds;
            for (uint32_t r = 0; r < total; ++r) {
                if (term[r]) continue;
                unrank(r, perm);
                int nu_here = nu2[r];
                for (int k = 2; k <= n; ++k) {
                    if (NEVER_BREAK && k < n && adj(perm[k - 1], perm[k])) continue;  // never cut inside a run
                    // flip prefix of k
                    uint8_t q[MAX_N]; memcpy(q, perm, n);
                    for (int i = 0; i < k / 2; ++i) { uint8_t t = q[i]; q[i] = q[k - 1 - i]; q[k - 1 - i] = t; }
                    uint32_t r2 = rank_of(q);
                    int drop2 = nu_here - nu2[r2];       // 2*(nu drop); flips cost 2 in these units
                    // debt in nu-units: d' = d + 1 - drop; using half-units: 2d' = 2d + 2 - drop2
                    for (int d = -SURP; d <= c; ++d) {
                        if (win[(size_t)r * L + (d + SURP)]) continue;
                        int d2x = 2 * d + 2 - drop2;      // twice the new debt
                        if (d2x % 2) continue;             // parity: nu differences are integral in flips? keep exact
                        int dn = d2x / 2;
                        if (dn > c) continue;
                        if (dn < -SURP) dn = -SURP;
                        if (win[(size_t)r2 * L + (dn + SURP)]) { win[(size_t)r * L + (d + SURP)] = 1; changed = 1; }
                    }
                }
            }
        }
        uint32_t newly = 0, remaining = 0;
        for (uint32_t r = 0; r < total; ++r) {
            if (cap[r] == 255) {
                if (win[(size_t)r * L + (0 + SURP)]) { cap[r] = (uint8_t)c; ++newly; }
                else ++remaining;
            }
        }
        printf("n=%d cap=%d: states first winning at this cap %u, still unresolved %u (rounds %d)\n", n, c, newly, remaining, rounds);
        fflush(stdout);
        if (remaining == 0) break;
    }
    int dumpmin = argc > 3 ? atoi(argv[3]) : 99;
    for (uint32_t r = 0; r < total; ++r) if (cap[r] != 255 && cap[r] >= dumpmin) {
        unrank(r, perm); printf("STATE cap=%d nu2=%d :", cap[r], nu2[r]);
        for (int i = 0; i < n; ++i) printf(" %d", perm[i]); printf("\n");
    }
    // histogram
    uint32_t hist[8] = {0}; uint32_t unresolved = 0;
    for (uint32_t r = 0; r < total; ++r) { if (cap[r] == 255) ++unresolved; else if (cap[r] < 8) ++hist[cap[r]]; }
    printf("n=%d min-max-debt histogram:", n);
    for (int c = 0; c <= maxcap && c < 8; ++c) printf(" c%d=%u", c, hist[c]);
    printf(" unresolved=%u\n", unresolved);
    return 0;
}
