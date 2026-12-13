// Hybrid no-cut player with parity discipline, and a hill-climbing adversary.
// Values 0..n-1, cyclic adjacency (v ~ v+1 mod n). A unit is a maximal run. Moves never cut a run.
// Potential P = 3*S + 4*K (half units): S singles, K blocks. Cost of a macro = 2*flips - drop(P).
// Player: depth-D search over macro moves (SS, SB immediate, C3, ready merges, stuck fixes), minimising cost.
// Usage: hybrid n D iters seed [restarts]     (adversary)   or   hybrid 0 D < stacks   (play given stacks)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#define MAXN 256
static int n, D;
typedef struct { int p[MAXN]; } st_t;
static inline int adjv(int a, int b) { int d = a - b; if (d < 0) d += n; return d == 1 || d == n - 1; }
static inline void flip(int *p, int k) { for (int i = 0, j = k - 1; i < j; i++, j--) { int t = p[i]; p[i] = p[j]; p[j] = t; } }
// run structure
typedef struct { int pos[MAXN]; int rs[MAXN], re[MAXN]; int S, K; } info_t;
static void analyse(const int *p, info_t *f) {
    for (int i = 0; i < n; i++) f->pos[p[i]] = i;
    int i = 0; f->S = 0; f->K = 0;
    while (i < n) {
        int j = i;
        if (i + 1 < n && adjv(p[i], p[i + 1])) {
            int d = p[i + 1] - p[i]; if (d < 0) d += n; // 1 or n-1
            j = i + 1;
            while (j + 1 < n) { int d2 = p[j + 1] - p[j]; if (d2 < 0) d2 += n; if (d2 == d) j++; else break; }
        }
        for (int t = i; t <= j; t++) { f->rs[t] = i; f->re[t] = j; }
        if (j == i) f->S++; else f->K++;
        i = j + 1;
    }
}
static int ODDW = 0;
static const int *curp;
static int oddgaps(const int *p, const info_t *f) {
    if (f->K == 0) return (n & 1);
    char sg[MAXN]; for (int v = 0; v < n; v++) { int q = f->pos[v]; sg[v] = (f->rs[q] == f->re[q]); }
    int v0 = 0; while (sg[v0]) v0++;            // a value inside a block
    int odd = 0, len = 0;
    for (int t = 1; t <= n; t++) { int v = (v0 + t) % n; if (sg[v]) len++; else { odd += (len & 1); len = 0; } }
    return odd;
}
static inline int pot(const info_t *f) { return 3 * f->S + 4 * f->K + (ODDW ? ODDW * oddgaps(curp, f) : 0); }
static inline int is_single(const info_t *f, int v) { int q = f->pos[v]; return f->rs[q] == f->re[q]; }
// macro move = up to 2 flips
typedef struct { int k1, k2; } mv_t;
// generate candidate macro moves for state p
static int gen(const int *p, const info_t *f, mv_t *out, int maxout) {
    int m = 0;
    int top = p[0]; int tlen = f->re[0] + 1; // top unit occupies 0..tlen-1
    int nb[2] = { (top + 1) % n, (top + n - 1) % n };
    // immediate glues of the top value
    for (int s = 0; s < 2; s++) {
        int w = nb[s]; int q = f->pos[w];
        if (q < tlen) continue;              // inside the top unit
        if (f->rs[q] != q) continue;         // w must be the top value of its unit
        if (tlen > 1 || 1) { if (m < maxout) { out[m].k1 = q; out[m].k2 = 0; m++; } }
    }
    // ready merges anywhere: values a~b in different units, a's unit above b's unit,
    // a is the bottom value of its unit (or single). Two variants by where b sits in its unit.
    for (int a = 0; a < n; a++) {
        int qa = f->pos[a]; if (f->re[qa] != qa) continue;      // a must be bottom value of its unit
        for (int s = 0; s < 2; s++) {
            int b = s ? (a + n - 1) % n : (a + 1) % n; int qb = f->pos[b];
            if (qb <= qa) continue; if (f->rs[qb] == f->rs[qa]) continue;
            if (qb == qa + 1) continue; // stack neighbours but not merged: wrong orientation, handled below as general case
            int k1, k2;
            if (f->rs[qb] == qb) { // b faces up: cut below a's unit, then glue onto b
                k1 = qa + 1; k2 = qb; if (k1 == 1 && f->rs[0] == f->re[0]) continue; // flipping a lone single is a no-op
                if (m < maxout) { out[m].k1 = k1; out[m].k2 = k2; m++; }
            }
            if (f->re[qb] == qb) { // b faces down: cut below b's unit, then flip everything above a's unit
                k1 = qb + 1; k2 = qb - qa; // after first flip a's unit top is at position qb - qa
                if (m < maxout) { out[m].k1 = k1; out[m].k2 = k2; m++; }
            }
        }
    }
    return m;
}
static int apply(int *p, mv_t mv) { int fl = 0; if (mv.k1 > 1) { flip(p, mv.k1); fl++; } if (mv.k2 > 1) { flip(p, mv.k2); fl++; } return fl; }
static int done(const info_t *f) { return f->S + f->K == 1; }
// depth-limited search: returns min cost (half units) over d macro moves; cost of stopping = 0
static int search(int *p, int d, mv_t *best) {
    info_t f; analyse(p, &f); curp = p;
    if (done(&f)) return -1000;
    mv_t mv[4 * MAXN]; int m = gen(p, &f, mv, 4 * MAXN);
    int P0 = pot(&f); int bestc = 1 << 20; int q[MAXN];
    for (int i = 0; i < m; i++) {
        memcpy(q, p, sizeof(int) * n); int fl = apply(q, mv[i]);
        info_t g; analyse(q, &g); curp = q; int c = 2 * fl - (P0 - pot(&g)); curp = p;
        if (c > 1 + ODDW) continue;
        if (d > 1) { mv_t dummy; int r = search(q, d - 1, &dummy); if (r < 0 || 1) c += (r < -500 ? r : r); }
        if (c < bestc) { bestc = c; if (best) *best = mv[i]; }
    }
    if (bestc == (1 << 20)) { // no move within budget: take the cheapest anyway
        for (int i = 0; i < m; i++) { memcpy(q, p, sizeof(int) * n); int fl = apply(q, mv[i]); info_t g; analyse(q, &g); curp = q; int c = 2 * fl - (P0 - pot(&g)); curp = p; if (c < bestc) { bestc = c; if (best) *best = mv[i]; } }
        if (bestc == (1 << 20)) { bestc = 4; if (best) { best->k1 = n; best->k2 = 0; } }
    }
    return bestc;
}
static int play(const int *start, int verbose) {
    int p[MAXN]; memcpy(p, start, sizeof(int) * n); int flips = 0;
    for (;;) {
        info_t f; analyse(p, &f); if (done(&f)) break;
        mv_t b; search(p, D, &b); int fl = apply(p, b); flips += fl;
        if (verbose) printf(" %d%s", b.k1, b.k2 ? "+" : ""); if (verbose && b.k2) printf("%d", b.k2);
        if (fl == 0 || flips > 6 * n) { flips = 9999; break; }
    }
    if (verbose) printf("\n");
    return flips;
}
static uint64_t rng = 88172645463325252ULL;
static uint64_t xr(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }
int main(int argc, char **argv) {
    n = atoi(argv[1]); D = atoi(argv[2]); if (getenv("ODDW")) ODDW = atoi(getenv("ODDW"));
    if (n == 0) {
        static char line[1 << 16];
        while (fgets(line, sizeof line, stdin)) { int p[MAXN]; n = 0; char *s = line, *e; for (;;) { long v = strtol(s, &e, 10); if (e == s) break; p[n++] = (int)v; s = e; }
            if (!n) continue; int mn = p[0]; for (int i = 0; i < n; i++) if (p[i] < mn) mn = p[i]; for (int i = 0; i < n; i++) p[i] -= mn;
            int fl = play(p, 0); printf("n=%d flips=%d ratio=%.4f excess=%.1f\n", n, fl, (double)fl / n, fl - 1.5 * n); }
        return 0;
    }
    int iters = atoi(argv[3]); rng ^= (uint64_t)atoll(argv[4]) * 0x9E3779B97F4A7C15ULL; int restarts = argc > 5 ? atoi(argv[5]) : 1;
    int gbest = 0; int gp[MAXN];
    for (int r = 0; r < restarts; r++) {
        int p[MAXN]; for (int i = 0; i < n; i++) p[i] = i; for (int i = n - 1; i > 0; i--) { int j = (int)(xr() % (uint64_t)(i + 1)); int t = p[i]; p[i] = p[j]; p[j] = t; }
        int cur = play(p, 0); int rbest = cur; int rp[MAXN]; memcpy(rp, p, sizeof(int) * n); double T0 = argc > 6 ? atof(argv[6]) : 0.7;
        for (int it = 0; it < iters; it++) {
            int a = (int)(xr() % (uint64_t)n), b = (int)(xr() % (uint64_t)n); if (a == b) continue;
            int q[MAXN]; memcpy(q, p, sizeof(int) * n);
            int kind = (int)(xr() % 3);
            if (kind == 0) { int t = q[a]; q[a] = q[b]; q[b] = t; }
            else if (kind == 1) { int v = q[a]; if (a < b) { for (int i = a; i < b; i++) q[i] = q[i + 1]; } else { for (int i = a; i > b; i--) q[i] = q[i - 1]; } q[b] = v; }
            else { if (a > b) { int t = a; a = b; b = t; } for (int i = a, j = b; i < j; i++, j--) { int t = q[i]; q[i] = q[j]; q[j] = t; } }
            int c = play(q, 0); if (c >= 9999) continue;
            double T = T0 * (1.0 - (double)it / iters); double u = (double)(xr() >> 11) / 9007199254740992.0;
            if (c >= cur || (T > 0 && u < exp((c - cur) / T))) { cur = c; memcpy(p, q, sizeof(int) * n); }
            if (cur > rbest) { rbest = cur; memcpy(rp, p, sizeof(int) * n); }
        }
        if (rbest > gbest) { gbest = rbest; memcpy(gp, rp, sizeof(int) * n); }
    }
    printf("n=%d D=%d worst flips=%d ratio=%.4f excess over 1.5n=%.1f (record allows %.1f)\n", n, D, gbest, (double)gbest / n, gbest - 1.5 * n, 3.0 * n / 22);
    for (int i = 0; i < n; i++) printf("%d ", gp[i]); printf("\n");
    return 0;
}
