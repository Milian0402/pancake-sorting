// Hill-climb for stacks on which the chain-lookahead sorter (depth D) uses many flips.
// Usage: attack_chain n D iters seed
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXN 256
static int n, p[MAXN + 2], D;
static inline int adj(int a, int b) { int d = a - b; return d == 1 || d == -1; }
static inline void flip(int k) { for (int i = 0, j = k - 1; i < j; i++, j--) { int t = p[i]; p[i] = p[j]; p[j] = t; } }
static int chain(int d) { if (d == 0) return 0; int best = 0, x = p[0];
    for (int k = 2; k <= n; k++) { if (!adj(x, p[k]) || adj(p[k - 1], p[k])) continue; flip(k); int c = 1 + chain(d - 1); flip(k); if (c > best) best = c; if (best == d) break; } return best; }
static int bp(void) { int b = 0; for (int i = 0; i < n; i++) b += !adj(p[i], p[i + 1]); return b; }
static int sortcount(const int *s) {
    memcpy(p, s, sizeof(int) * n); p[n] = n + 1; int flips = 0;
    while (bp() > 0) { int x = p[0], bestk = -1, bestv = -1, g = 0;
        for (int k = 2; k <= n; k++) { if (!adj(x, p[k]) || adj(p[k - 1], p[k])) continue; flip(k); int v = chain(D); flip(k); if (v > bestv) { bestv = v; bestk = k; } g = 1; }
        if (!g) for (int k = 2; k <= n; k++) { if (adj(p[k - 1], p[k])) continue; flip(k); int v = chain(D); flip(k); if (v > bestv) { bestv = v; bestk = k; } }
        flip(bestk); flips++; if (flips > 4 * n) break; }
    return flips; }
int main(int argc, char **argv) {
    n = atoi(argv[1]); D = atoi(argv[2]); int iters = atoi(argv[3]); srand(atoi(argv[4]));
    int s[MAXN], t[MAXN]; for (int i = 0; i < n; i++) s[i] = i + 1;
    for (int i = n - 1; i > 0; i--) { int j = rand() % (i + 1); int x = s[i]; s[i] = s[j]; s[j] = x; }
    int cur = sortcount(s);
    for (int it = 0; it < iters; it++) {
        memcpy(t, s, sizeof(int) * n);
        int a = rand() % n, b = rand() % n; if (a == b) continue;
        if (rand() & 1) { int x = t[a]; t[a] = t[b]; t[b] = x; }
        else { int x = t[a]; if (a < b) memmove(t + a, t + a + 1, sizeof(int) * (b - a)); else memmove(t + b + 1, t + b, sizeof(int) * (a - b)); t[b] = x; }
        int v = sortcount(t);
        if (v >= cur) { cur = v; memcpy(s, t, sizeof(int) * n); }
    }
    printf("n=%d D=%d worst found: %d flips (ratio %.3f) :", n, D, cur, (double)cur / n);
    for (int i = 0; i < n; i++) printf(" %d", s[i]); printf("\n");
    return 0;
}
