/* strip_probe.c — exhaustive backward BFS over the signed-strip model.
 *
 * Mirrors src/check_three_halves_batching.py (part 2) EXACTLY:
 *
 *   state = top-first sequence of tokens:
 *           signed blocks A0..Ar (each carries an orientation sign),
 *           optionally the unsigned DISTINCT pair singles p and q,
 *           and `s` unsigned IDENTICAL spectators.
 *   move  = choose k in 1..n, reverse the first k tokens and flip the
 *           sign of every A token inside the reversed prefix.  Every
 *           such move is an involution, so the move graph is undirected
 *           and forward BFS from the goal set equals backward BFS.
 *   goal  = a specified contiguous window occurs ANYWHERE in the state,
 *           in either of its two forms (upright / reversed-complement),
 *           exactly as chain_goal_windows / pair_goal_windows build them:
 *             chain          : [Ar+ .. A0+]              [A0- .. Ar-]
 *             pair, end=top  : [q p Ar+ .. A0+]          [A0- .. Ar- p q]
 *             pair, end=bot  : [Ar+ .. A0+ q p]          [p q A0- .. Ar-]
 *   BFS   = multi-source from all goal states over the FULL state space
 *           (all multiset arrangements x all 2^(r+1) sign assignments).
 *
 * Reported: worst distance among states whose TOP token is A0 (either
 * sign, plus the split by sign), worst among all states, unreachables.
 *
 * Encoding: 4 bits per token packed into one u64 (n <= 14 tokens):
 *   A_i upright -> 2i, A_i flipped -> 2i+1   (sign flip = XOR 1)
 *   p -> 2(r+1), q -> 2(r+1)+1, spectator -> next free code.
 * Distance table: DENSE PERFECT RANKING (multiset-permutation rank of
 * the unsigned arrangement, times 2^(r+1), plus the sign bits) into a
 * 1-byte-per-state array.  This is strictly more memory-frugal than an
 * open-addressing table (no keys stored, load factor exactly 1.0); it
 * is what lets chain r=6 s=7 (2.21e9 states) fit in ~2.1 GiB.
 *
 * Build:  cc -O2 -o strip_probe strip_probe.c -lpthread
 * Run:    strip_probe <chain|pair_top|pair_bottom> <r> <s> [max_gb]
 * Exit 3 = configuration refused by the memory guard (never allocated).
 */

#include <inttypes.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

typedef uint64_t u64;
typedef uint32_t u32;
typedef uint8_t u8;

/* ------------------------------------------------ configuration (globals) */
static int R;                 /* blocks A0..AR                  */
static int NS;                /* spectator count                */
static int HAS_PAIR;          /* pair singles p,q present?      */
static int NTOK;              /* total tokens n                 */
static u32 ATH;               /* A codes are < ATH = 2(R+1)     */
static u32 PCODE, QCODE;      /* nibble codes for p, q          */
static u32 SCODE;             /* nibble code for spectator      */
static int NDIST;             /* number of distinct ranked ids  */
static u32 DFULL;             /* full distinct-id avail mask    */
static int SIGNBITS;          /* R+1                            */
static u64 NARR, NSTATES;
static u64 F[16][16];         /* F[m][s] = m!/s!                */
static u8 *dist;

static int NWIN;
static u64 WPACK[2], WMASK[2];
static int WLEN[2];

static int NTHREADS = 8;

/* ----------------------------------------------------------------- basics */
static void die(const char *msg) { fprintf(stderr, "strip_probe: %s\n", msg); exit(1); }

static void build_F(void) {
    for (int s = 0; s < 16; s++) {
        F[s][s] = 1;
        for (int m = s + 1; m < 16; m++) F[m][s] = F[m - 1][s] * (u64)m;
    }
}

static double now_s(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

/* token at position j (position 0 = TOP of the stack) */
static inline u32 nib(u64 st, int j) { return (u32)((st >> (4 * j)) & 0xF); }

/* one move: reverse first k tokens, flip sign of every A token in prefix */
static inline u64 do_move(u64 st, int k) {
    u64 pre = 0;
    for (int j = 0; j < k; j++) {
        u64 c = (st >> (4 * j)) & 0xF;
        if (c < ATH) c ^= 1;
        pre |= c << (4 * (k - 1 - j));
    }
    u64 mask = (1ULL << (4 * k)) - 1;
    return (st & ~mask) | pre;
}

static inline int is_goal(u64 st) {
    for (int w = 0; w < NWIN; w++) {
        u64 pat = WPACK[w], msk = WMASK[w];
        int lim = NTOK - WLEN[w];
        for (int o = 0; o <= lim; o++)
            if (((st >> (4 * o)) & msk) == pat) return 1;
    }
    return 0;
}

/* --------------------------------------------------- perfect rank/unrank
 * Unsigned ranking alphabet (increasing): A0..AR -> ids 0..R, then p,q
 * (ids R+1, R+2, pair configs only), spectator LAST (largest).  Distinct
 * ids all have multiplicity 1; the spectator has multiplicity NS.
 * index = arrangement_rank * 2^(R+1) + sign bits (bit i = A_i flipped). */

static inline u64 rank_state(u64 st) {
    u64 arr = 0;
    u32 signs = 0;
    u32 avail = DFULL;
    int m = NTOK, sp = NS;
    for (int j = 0; j < NTOK; j++) {
        u32 c = (u32)((st >> (4 * j)) & 0xF);
        if (c < ATH) {                       /* A token */
            u32 id = c >> 1;
            signs |= (c & 1u) << id;
            arr += (u64)__builtin_popcount(avail & ((1u << id) - 1)) * F[m - 1][sp];
            avail &= ~(1u << id);
        } else if (c == SCODE) {             /* spectator: largest id */
            arr += (u64)__builtin_popcount(avail) * F[m - 1][sp];
            sp--;
        } else {                             /* p or q */
            u32 id = c - (R + 1);            /* PCODE=2(R+1) -> id R+1, QCODE -> R+2 */
            arr += (u64)__builtin_popcount(avail & ((1u << id) - 1)) * F[m - 1][sp];
            avail &= ~(1u << id);
        }
        m--;
    }
    return (arr << SIGNBITS) | signs;
}

static inline u64 unrank_state(u64 idx) {
    u32 signs = (u32)(idx & ((1u << SIGNBITS) - 1));
    u64 arr = idx >> SIGNBITS;
    u32 avail = DFULL;
    int m = NTOK, sp = NS;
    u64 st = 0;
    for (int j = 0; j < NTOK; j++) {
        u64 w = F[m - 1][sp];
        u32 ndist = (u32)__builtin_popcount(avail);
        u32 c;
        if (arr < (u64)ndist * w) {          /* a distinct token comes next */
            u32 which = (u32)(arr / w);
            arr %= w;
            u32 t = avail;
            for (u32 z = 0; z < which; z++) t &= t - 1;
            u32 id = (u32)__builtin_ctz(t);
            avail &= ~(1u << id);
            if ((int)id <= R) c = 2 * id + ((signs >> id) & 1u);
            else              c = ATH + (id - (u32)(R + 1));
        } else {                             /* spectator comes next */
            arr -= (u64)ndist * w;
            c = SCODE;
            sp--;
        }
        st |= (u64)c << (4 * j);
        m--;
    }
    return st;
}

/* --------------------------------------------------------------- printing */
static void sprint_state(u64 st, char *buf) {
    char *o = buf;
    for (int j = 0; j < NTOK; j++) {
        u32 c = nib(st, j);
        if (j) *o++ = ' ';
        if (c < ATH)            o += sprintf(o, "A%u%c", c >> 1, (c & 1) ? '-' : '+');
        else if (c == SCODE)    *o++ = 's';
        else                    *o++ = (c == PCODE) ? 'p' : 'q';
    }
    *o = 0;
}

/* ------------------------------------------------------------ setup/goals */
static void setup(const char *mode, int r, int s) {
    R = r; NS = s;
    int pair_top = 0;
    if      (!strcmp(mode, "chain"))       HAS_PAIR = 0;
    else if (!strcmp(mode, "pair_top"))  { HAS_PAIR = 1; pair_top = 1; }
    else if (!strcmp(mode, "pair_bottom")) HAS_PAIR = 1;
    else die("mode must be chain | pair_top | pair_bottom");

    ATH = 2 * (u32)(R + 1);
    if (HAS_PAIR) { PCODE = ATH; QCODE = ATH + 1; SCODE = ATH + 2; NDIST = R + 3; }
    else          { PCODE = 0xFFu; QCODE = 0xFFu; SCODE = ATH;     NDIST = R + 1; }
    if (SCODE > 15) die("token codes exceed 4 bits (r too large)");
    NTOK = (R + 1) + (HAS_PAIR ? 2 : 0) + NS;
    if (NTOK > 14) die("more than 14 tokens: packed u64 overflow");
    DFULL = (1u << NDIST) - 1;
    SIGNBITS = R + 1;
    NARR = F[NTOK][NS];
    NSTATES = NARR << SIGNBITS;

    /* goal windows, positions read top-first (position 0 = window top) */
    if (!HAS_PAIR) {
        NWIN = 2; WLEN[0] = WLEN[1] = R + 1;
        u64 up = 0, dn = 0;
        for (int j = 0; j <= R; j++) {
            up |= (u64)(2 * (R - j))     << (4 * j);   /* Ar+ .. A0+ */
            dn |= (u64)(2 * j + 1)       << (4 * j);   /* A0- .. Ar- */
        }
        WPACK[0] = up; WPACK[1] = dn;
    } else {
        NWIN = 2; WLEN[0] = WLEN[1] = R + 3;
        u64 w0 = 0, w1 = 0;
        if (pair_top) {
            /* [q p Ar+ .. A0+]  and  [A0- .. Ar- p q] */
            w0 = (u64)QCODE | ((u64)PCODE << 4);
            for (int j = 0; j <= R; j++) w0 |= (u64)(2 * (R - j)) << (4 * (2 + j));
            for (int j = 0; j <= R; j++) w1 |= (u64)(2 * j + 1)   << (4 * j);
            w1 |= (u64)PCODE << (4 * (R + 1));
            w1 |= (u64)QCODE << (4 * (R + 2));
        } else {
            /* [Ar+ .. A0+ q p]  and  [p q A0- .. Ar-] */
            for (int j = 0; j <= R; j++) w0 |= (u64)(2 * (R - j)) << (4 * j);
            w0 |= (u64)QCODE << (4 * (R + 1));
            w0 |= (u64)PCODE << (4 * (R + 2));
            w1 = (u64)PCODE | ((u64)QCODE << 4);
            for (int j = 0; j <= R; j++) w1 |= (u64)(2 * j + 1) << (4 * (2 + j));
        }
        WPACK[0] = w0; WPACK[1] = w1;
    }
    for (int w = 0; w < NWIN; w++) WMASK[w] = (1ULL << (4 * WLEN[w])) - 1;
}

/* ------------------------------------------------------------- self-tests */
static u64 splitmix(u64 *x) {
    u64 z = (*x += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

static void selftest(void) {
    u64 checked = 0;
    if (NSTATES <= (1ULL << 24)) {
        for (u64 i = 0; i < NSTATES; i++) {
            if (rank_state(unrank_state(i)) != i) die("selftest: roundtrip failed");
            checked++;
        }
    } else {
        u64 seed = 0xC0FFEE;
        for (int t = 0; t < 4000000; t++) {
            u64 i = splitmix(&seed) % NSTATES;
            if (rank_state(unrank_state(i)) != i) die("selftest: roundtrip failed");
            checked++;
        }
    }
    /* involution + A0-top rank criterion on random states */
    u64 seed = 0xDECAF;
    for (int t = 0; t < 2000; t++) {
        u64 i = splitmix(&seed) % NSTATES;
        u64 st = unrank_state(i);
        for (int k = 1; k <= NTOK; k++)
            if (do_move(do_move(st, k), k) != st) die("selftest: move not involution");
        int a0top_state = (nib(st, 0) >> 1) == 0 && nib(st, 0) < ATH;
        int a0top_rank = (i >> SIGNBITS) < F[NTOK - 1][NS];
        if (a0top_state != a0top_rank) die("selftest: A0-top rank criterion wrong");
        if (a0top_state && ((nib(st, 0) & 1u) != (i & 1u)))
            die("selftest: A0 sign bit criterion wrong");
    }
    printf("selftest: roundtrip OK (%" PRIu64 " indices), involution OK, A0-top criterion OK\n",
           checked);
}

/* -------------------------------------------------------------- BFS phases */
#define PH_GOALS 0
#define PH_EXPAND 1

static int g_phase, g_level;
static u64 g_goals;             /* atomic accumulate */
static int g_changed;           /* atomic flag       */

typedef struct { u64 lo, hi; } Range;

static void *worker(void *argp) {
    Range *rg = (Range *)argp;
    if (g_phase == PH_GOALS) {
        u64 local = 0;
        for (u64 i = rg->lo; i < rg->hi; i++) {
            if (is_goal(unrank_state(i))) {
                __atomic_store_n(&dist[i], 0, __ATOMIC_RELAXED);
                local++;
            }
        }
        __atomic_fetch_add(&g_goals, local, __ATOMIC_RELAXED);
    } else {
        int d = g_level, changed = 0;
        u8 nd = (u8)(d + 1);
        for (u64 i = rg->lo; i < rg->hi; i++) {
            if (__atomic_load_n(&dist[i], __ATOMIC_RELAXED) != (u8)d) continue;
            u64 st = unrank_state(i);
            for (int k = 1; k <= NTOK; k++) {
                u64 j = rank_state(do_move(st, k));
                if (__atomic_load_n(&dist[j], __ATOMIC_RELAXED) == 0xFF) {
                    __atomic_store_n(&dist[j], nd, __ATOMIC_RELAXED);
                    changed = 1;
                }
            }
        }
        if (changed) __atomic_store_n(&g_changed, 1, __ATOMIC_RELAXED);
    }
    return NULL;
}

static void run_phase(int phase, int level) {
    g_phase = phase; g_level = level; g_changed = 0;
    pthread_t th[64];
    Range rg[64];
    int T = NTHREADS > 64 ? 64 : NTHREADS;
    u64 chunk = (NSTATES + (u64)T - 1) / (u64)T;
    for (int t = 0; t < T; t++) {
        rg[t].lo = chunk * (u64)t;
        rg[t].hi = rg[t].lo + chunk;
        if (rg[t].hi > NSTATES) rg[t].hi = NSTATES;
        if (rg[t].lo > NSTATES) rg[t].lo = NSTATES;
        if (pthread_create(&th[t], NULL, worker, &rg[t])) die("pthread_create");
    }
    for (int t = 0; t < T; t++) pthread_join(th[t], NULL);
}

/* ------------------------------------------------------------------- main */
int main(int argc, char **argv) {
    build_F();
    if (argc < 4) {
        fprintf(stderr,
                "usage: strip_probe <chain|pair_top|pair_bottom> <r> <s> [max_gb]\n");
        return 1;
    }
    const char *mode = argv[1];
    int r = atoi(argv[2]), s = atoi(argv[3]);
    double max_gb = (argc > 4) ? atof(argv[4]) : 6.0;
    if (r < 1 || r > 6 || s < 0 || s > 9) die("r in 1..6, s in 0..9");
    const char *env = getenv("STRIP_THREADS");
    if (env) NTHREADS = atoi(env);
    if (NTHREADS < 1) NTHREADS = 1;

    setup(mode, r, s);

    double gib = (double)NSTATES / (1024.0 * 1024.0 * 1024.0);
    printf("== strip_probe mode=%s r=%d s=%d ==\n", mode, r, s);
    printf("tokens n=%d (A:%d pair:%d spect:%d)  states=%" PRIu64
           " (= %" PRIu64 " arrangements x 2^%d)  dist-table %.3f GiB  threads=%d\n",
           NTOK, R + 1, HAS_PAIR ? 2 : 0, NS, NSTATES, NARR, SIGNBITS, gib, NTHREADS);
    if (gib > max_gb) {
        printf("SKIP: estimated table %.3f GiB exceeds cap %.1f GiB; not allocated.\n",
               gib, max_gb);
        return 3;
    }

    dist = (u8 *)malloc(NSTATES);
    if (!dist) die("malloc failed");
    memset(dist, 0xFF, NSTATES);

    selftest();

    double t0 = now_s();
    run_phase(PH_GOALS, 0);
    if (g_goals == 0) die("no goal states found");
    printf("goals=%" PRIu64 " (dist 0)\n", g_goals);

    int d = 0;
    for (;;) {
        run_phase(PH_EXPAND, d);
        if (!g_changed) break;
        d++;
        if (d > 250) die("distance exceeded 250: impossible");
    }
    double t1 = now_s();

    /* statistics pass */
    u64 hist[257]; memset(hist, 0, sizeof hist);
    int worst_any = -1, worst_pos = -1, worst_neg = -1;
    u64 arg_any = 0, arg_pos = 0, arg_neg = 0, unreach = 0;
    u64 a0cut = F[NTOK - 1][NS];
    for (u64 i = 0; i < NSTATES; i++) {
        u8 dv = dist[i];
        if (dv == 0xFF) { unreach++; hist[256]++; continue; }
        hist[dv]++;
        if ((int)dv > worst_any) { worst_any = dv; arg_any = i; }
        if ((i >> SIGNBITS) < a0cut) {
            if ((i & 1u) == 0) { if ((int)dv > worst_pos) { worst_pos = dv; arg_pos = i; } }
            else               { if ((int)dv > worst_neg) { worst_neg = dv; arg_neg = i; } }
        }
    }
    int worst_a0 = worst_pos > worst_neg ? worst_pos : worst_neg;

    printf("level sizes:");
    for (int lv = 0; lv <= worst_any; lv++) printf(" %d:%" PRIu64, lv, hist[lv]);
    printf("\n");
    char buf[256];
    printf("worst A0-top = %d   [A0+ top: %d, A0- top: %d]\n", worst_a0, worst_pos, worst_neg);
    printf("worst any-top = %d\n", worst_any);
    printf("unreachable = %" PRIu64 "\n", unreach);
    if (worst_pos >= 0) { sprint_state(unrank_state(arg_pos), buf); printf("witness A0+ top (d=%d): %s\n", worst_pos, buf); }
    if (worst_neg >= 0) { sprint_state(unrank_state(arg_neg), buf); printf("witness A0- top (d=%d): %s\n", worst_neg, buf); }
    sprint_state(unrank_state(arg_any), buf);
    printf("witness any-top (d=%d): %s\n", worst_any, buf);
    printf("RESULT mode=%s r=%d s=%d states=%" PRIu64 " goals=%" PRIu64
           " load=1.000 worstA0top=%d pos=%d neg=%d worstany=%d unreach=%" PRIu64
           " secs=%.1f\n\n",
           mode, r, s, NSTATES, g_goals, worst_a0, worst_pos, worst_neg,
           worst_any, unreach, t1 - t0);
    free(dist);
    return 0;
}
