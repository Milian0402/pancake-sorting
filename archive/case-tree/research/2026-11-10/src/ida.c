// Exact prefix-reversal distance by IDA* with the breakpoint (gap) heuristic
// and a transposition table. Reads permutations (values 1..n, top first), one per line, from stdin.
// Usage: ida [maxwaste] [tablebits] [nodecap]
// Prints: n b d waste nodes | optimal flip sizes
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define MAXN 128
static int n;
static int p[MAXN + 1];
static uint64_t Z[MAXN + 1][MAXN + 2];
static uint64_t nodes, nodecap;
static int sol[4 * MAXN], sollen;

typedef struct { uint64_t key; int8_t rem; } tt_t;
static tt_t *tt; static uint64_t ttmask;

static uint64_t rng = 88172645463325252ULL;
static uint64_t xr(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }

static inline int adj(int a, int b) { int d = a - b; return d == 1 || d == -1; }

static uint64_t hashp(void) { uint64_t h = 0; for (int i = 0; i < n; i++) h ^= Z[i][p[i]]; return h; }

// returns 1 if solved within rem moves. h = current breakpoints.
static int dfs(int g, int rem, int h, int lastk) {
    if (h == 0) { sollen = g; return 1; }
    if (h > rem) return 0;
    nodes++;
    if (nodecap && nodes > nodecap) return 0;
    uint64_t key = hashp();
    tt_t *e = &tt[key & ttmask];
    if (e->key == key && e->rem >= rem) return 0;
    int slack = rem - h; // wasted budget remaining
    // pass 0: moves with dh=-1; pass 1: dh=0; pass 2: dh=+1
    for (int pass = 0; pass < 3; pass++) {
        if (pass == 1 && slack < 1) break;
        if (pass == 2 && slack < 2) break;
        for (int k = 2; k <= n; k++) {
            (void)lastk;
            int oldbp = !adj(p[k - 1], p[k]);
            int newbp = !adj(p[0], p[k]);
            int dh = newbp - oldbp;
            if (dh != pass - 1) continue;
            // apply
            for (int i = 0, j = k - 1; i < j; i++, j--) { int t = p[i]; p[i] = p[j]; p[j] = t; }
            sol[g] = k;
            int r = dfs(g + 1, rem - 1, h + dh, k);
            for (int i = 0, j = k - 1; i < j; i++, j--) { int t = p[i]; p[i] = p[j]; p[j] = t; }
            if (r) return 1;
            if (nodecap && nodes > nodecap) return 0;
        }
    }
    if (e->key != key || e->rem < rem) { e->key = key; e->rem = (int8_t)rem; }
    return 0;
}

int main(int argc, char **argv) {
    int maxwaste = argc > 1 ? atoi(argv[1]) : 99;
    int bits = argc > 2 ? atoi(argv[2]) : 24;
    nodecap = argc > 3 ? strtoull(argv[3], 0, 10) : 0;
    tt = calloc((size_t)1 << bits, sizeof(tt_t)); ttmask = ((uint64_t)1 << bits) - 1;
    for (int i = 0; i <= MAXN; i++) for (int v = 0; v <= MAXN + 1; v++) Z[i][v] = xr() ^ (xr() << 1);
    char line[8192];
    while (fgets(line, sizeof line, stdin)) {
        n = 0; char *s = line; char *end;
        for (;;) { long v = strtol(s, &end, 10); if (end == s) break; p[n++] = (int)v; s = end; }
        if (n == 0) continue;
        p[n] = n + 1;
        int b = 0; for (int i = 0; i < n; i++) b += !adj(p[i], p[i + 1]);
        int found = 0; uint64_t total = 0; int w;
        for (w = 0; w <= maxwaste; w++) {
            memset(tt, 0, ((size_t)1 << bits) * sizeof(tt_t));
            nodes = 0;
            int r = dfs(0, b + w, b, -1);
            total += nodes;
            if (r) { found = 1; break; }
            if (nodecap && nodes > nodecap) { found = -1; break; }
            fprintf(stderr, "  n=%d waste>%d (nodes %llu)\n", n, w, (unsigned long long)nodes);
        }
        if (found == 1) {
            printf("n=%d b=%d d=%d waste=%d nodes=%llu |", n, b, sollen, sollen - b, (unsigned long long)total);
            for (int i = 0; i < sollen; i++) printf(" %d", sol[i]);
            printf("\n");
        } else if (found == -1) printf("n=%d b=%d waste>=%d (node cap hit at this level; undetermined) nodes=%llu\n", n, b, w, (unsigned long long)total);
        else printf("n=%d b=%d waste>%d nodes=%llu\n", n, b, maxwaste, (unsigned long long)total);
        fflush(stdout);
    }
    return 0;
}
