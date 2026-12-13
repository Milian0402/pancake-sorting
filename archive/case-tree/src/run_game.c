/*
 * The run game: prefix reversal with the score t + 2 r(pi_t).
 *
 * After any t flips the stack can be finished in at most 2 r + 4 more, where
 * r is the number of maximal runs (stack segments of target-adjacent values,
 * cyclic target): Theorem 2.1 of notebook/record-proof.md sorts r signed atoms
 * into one cyclic run in at most 2 r flips (a single value is a one-value
 * atom, as in Theorem B of notebook/idle-flips-and-bail-out.md), and Hunter's
 * Lemma 2.2 adds at most 4. So for every play and every t,
 *
 *     f(pi) <= t + 2 r(pi_t) + 4.
 *
 * Nothing here depends on a partner matching: a flip that glues the old top
 * value onto a target neighbour sitting at the top of its run lowers r by one,
 * whichever neighbour it is. Hunter's potential nu = 3S/2 + 2B agrees with 2r
 * once no free value is left, so a unit-game play of debt d reaches the score
 * nu_0 + d; scores below are reported as min_t (t + 2 r_t) - nu_0 so that they
 * compare directly with unit-game debts.
 *
 * Usage:
 *   run_game play PLAYER v0 v1 ...        score (min_t (t + 2 r_t) - nu_0)
 *   run_game tape PLAYER v0 v1 ...        score, argmin t, r there, and the cuts up to it
 *   run_game grow PLAYER TARGET TRIES POLISH SEED v0 v1 ...
 *   run_game anneal PLAYER N ITERS SEED
 * Players: greedy (merge whenever possible, choosing the merge that leaves
 * more merges; at a stuck top the run-boundary cut whose greedy merge chain
 * is longest), lookH<k> (receding-horizon search, see below), groupK_O (the
 * greedy, gluing only inside groups of K consecutive values starting at O, or
 * between runs whose groups are complete), bestgroupK (the best offset), rgr_S
 * (random glue, else a random cut after which a glue exists; seed S), rgt_S (the same,
 * preferring glues whose exposed run is not a trap), rgs_S (rgt, preferring to
 * expose a lone value), rgavgK, rgtavgK and rgsavgK
 * (the mean of rgr_1..rgr_K). Mode "profile PLAYER K stack" prints the waste
 * after each tenth of the glues (notebook/randomized-run-game.md).
 *
 * The repair player of notebook/gap-potential.md: mode "repstat MODE K stack" prints its
 * counts (good and bad glues, wasted flips, uncharged wasted flips, potential losses) and
 * the bound f <= 2 (r_0 - 1) - good + uncharged + 6, over seeds 1..K. As grow objectives,
 * rpbM_K is 100 (mean bound - 18 n / 11) and rpfM_K the mean flips minus nu_0. Modes:
 * 0 prefer lone-lone glues, 1 avoid them, 2 no preference, 3 fewest short gaps left,
 * 4 the parity rule, 5 parity rule and junction fix, 6 mode 3 and junction fix, 7 mode 2
 * and junction fix, 8 parity rule with one-step cost lookahead, 9 mode 8 and a search
 * for a free repair. Ties: avoid exposing a trap, then random. REPTRACE=1 prints the
 * stuck positions. earlyF_K is 100 (mean of t + 2 r_t after F% of the glues of rgt_1..K
 * - 18 n / 11).
 *
 * Section 7 of that note: the potential Phi = glues - wasted flips + sum of g over gaps.
 * "nlplay DMAX K stack" and "nltape DMAX SEED stack" run the never-losing player (parity
 * glues; when stuck, the shortest sequence of at most DMAX flips whose values add up to at
 * least 0); nlbD_K is a grow objective (1000 losses + 10 long repairs). "exhaustsafe N D",
 * "safescan N TRIALS D SEED", "hardstuck N ITERS D SEED", "bestseq D stack" and
 * "costlyscan MODE K D stack" measure how long non-losing sequences from stuck positions are.
 *
 * Section 8 (K-safety): "ksafe1 K DEPTH stack", "exhaustksafe N K DEPTH", "ksafescan N TRIALS K
 * DEPTH SEED" and "hardksafe N ITERS KMAX DEPTH SEED" test whether stuck positions are K-safe;
 * "ksplay DMAX K SEEDS stack" and "kstape DMAX K SEED stack" run the K-safe player, and ksbD_S
 * is its grow objective (100000 unsafe positions + 1000 losses + 10 K-safe blocks).
 * "ksafefrac", "firstflip" and "greedyscan" count which first flips start K-safe blocks.
 * "resetplay SEEDS stack" and "resettrack SEEDS stack" run the reset player (free repairs,
 * else flip the whole stack); rstS, rslS and rdbS are its grow objectives (resets, potential
 * loss, outstanding debt); "resetevents SEEDS stack" prints its event strings. "fhscan N DMAX"
 * surveys the stuck stacks of N without a free one-waste repair; "twoblock N ITERS DMAX SEED"
 * hill-climbs the two-block family for long repairs, and "showseq DMAX stack" prints a
 * shortest non-losing repair. Section 9: repstat also reports natural and stalled junction
 * presentations; coinM_K is the grow objective 100 (stalled - natural + glues worth -1), and
 * SEEDOFF shifts repstat's seeds. Section 10: modes 11 and 12 restart at random only without a
 * free repair; modes 13 (parity glues) and 14 (random glues) lift a uniformly random run at
 * every stuck position; repstat also counts stalls at the first glue after a restart (section 11).
 * coinmix_K (section 13) averages the coin objective over modes 5, 7, 9 and 13; invcoinM_K
 * (section 14) takes the better of the stack and its inverse, against the exact allowance.
 * Mode 15 (section 16) aims half of its restarts between the runs of close junctions. Modes 16
 * and 17 (section 17) glue the junction behind every stuck long top run at once. repstat also
 * counts restarts repaid by their next glue; repaidM_K (section 18) is the matching objective.
 * Section 19: repstat's "Theorem C''" line (wasted flips repaid by their next glue, for any
 * mode); grow objectives anyrepM_K and fhstallM_K (fully hostile stuck positions, modes 11, 12).
 * Section 20: "hlemma N" checks Lemma H and Lemma R on every stuck stack of N. Section 21: mode 11
 * as a game ("m11play", "advcoin", ADVMASK, "fhgaps" with CHAINQ, "chainex N", "hardchain"), grow
 * objectives advfh_K, advbd_K, advhn_K, advfr_K, advls_K, advlh_K (an adversary picks the coins),
 * chainq_K, detlsR, detbdR (fixed rules instead of coins) and rlossM_K. Section 22: "chainlen N",
 * "chainval N", "chainlenpos stack" and "hardlen" (the expected chain after a restart). Section 23:
 * "chaintypes stack", "typesall N MINRUNS", "chaincred N" and hardlen with HARDTYPE, HARDCRED and
 * TYPEW (credits by glue type). Section 24: advcoin also prints stalls, single stuck tops, junctions
 * and glues; "jstalls SEEDS K stack" (stalls per junction and their expectations at appearance).
 * Section 25: advcoin also prints pair formations, those right after a restart, and restarts.
 * Section 26: "lemmab N" (no glue worth -1 under the parity rule). Section 27: advcoin prints the
 * stuck positions by tenth of the glues and the odd end glues; grow objective sigma_K. Section 28:
 * "escape SEEDS K stack" and "hardescape" (the chance of meeting no further fully hostile position);
 * section 29: escape also prints both sides of the escape identity. Section 30: ALLRESTART=1 (restarts
 * over every run boundary).
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAXN 1024

typedef struct {
    int n, p[MAXN], pos[MAXN];
    int r;                /* number of runs */
    int brk[MAXN];        /* brk[i] = 1 if positions i-1, i are not target-adjacent (i >= 1) */
} St;

static inline int tadj(int a, int b, int n) {
    int d = a - b;
    if (d < 0) d = -d;
    return d == 1 || d == n - 1;
}

static void recount(St *s) {
    int r = 1;
    s->brk[0] = 1;
    for (int i = 1; i < s->n; i++) {
        s->brk[i] = !tadj(s->p[i - 1], s->p[i], s->n);
        r += s->brk[i];
    }
    s->r = r;
}

static void init_state(St *s, const int *P, int n) {
    s->n = n;
    memcpy(s->p, P, n * sizeof(int));
    for (int i = 0; i < n; i++) s->pos[P[i]] = i;
    recount(s);
}

/* flip the first k values and update r incrementally: only the boundary at k changes */
static void flip(St *s, int k) {
    int *p = s->p, n = s->n;
    int before = (k < n) ? !tadj(p[k - 1], p[k], n) : 0;
    for (int i = 0, j = k - 1; i < j; i++, j--) { int t = p[i]; p[i] = p[j]; p[j] = t; }
    for (int i = 0; i < k; i++) s->pos[p[i]] = i;
    /* inside the prefix the boundaries are mirrored */
    for (int i = 1, j = k - 1; i < j; i++, j--) { int t = s->brk[i]; s->brk[i] = s->brk[j]; s->brk[j] = t; }
    if (k < n) {
        int after = !tadj(p[k - 1], p[k], n);
        s->brk[k] = after;
        s->r += after - before;
    }
}

/* grouping (players groupK_O): the cycle is cut into groups of K consecutive
 * values starting at O; a glue is allowed inside a group, or between two runs
 * whose groups are complete (every value of the group in that run). K = 0: no
 * restriction. */
static int group_k = 0, group_off = 0;
static inline int group_of(int v, int n) { return ((v - group_off) % n + n) % n / group_k; }
static int group_complete(const St *s, int v) {
    int n = s->n, lo = s->pos[v], hi = s->pos[v];
    while (lo > 0 && !s->brk[lo]) lo--;
    while (hi + 1 < n && !s->brk[hi + 1]) hi++;
    int g = group_of(v, n), first = (g * group_k + group_off) % n;
    for (int i = 0; i < group_k; i++) {
        int w = (first + i) % n;
        if (group_of(w, n) != g) break;
        if (s->pos[w] < lo || s->pos[w] > hi) return 0;
    }
    return 1;
}
static int glue_allowed(const St *s, int x, int y) {
    if (!group_k) return 1;
    int n = s->n;
    if (group_of(x, n) == group_of(y, n)) return 1;
    return group_complete(s, x) && group_complete(s, y);
}

/* merging cuts: k at a run boundary (brk[k]), k < n, with p[k] target-adjacent to p[0] */
static int merges(const St *s, int *ks) {
    int c = 0, n = s->n, x = s->p[0];
    int ys[2] = {(x + 1) % n, (x + n - 1) % n};
    for (int j = 0; j < 2; j++) {
        int k = s->pos[ys[j]];
        if (k >= 1 && k < n && s->brk[k] && glue_allowed(s, x, ys[j])) {
            if (c == 1 && ks[0] == k) continue;
            ks[c++] = k;
        }
    }
    return c;
}

/* length of the greedy merge chain from s, at most D, following the first merge */
static int chain(St *s, int D) {
    int ks[2], len = 0, stack[64];
    while (len < D) {
        if (!merges(s, ks)) break;
        stack[len++] = ks[0];
        flip(s, ks[0]);
    }
    for (int i = len - 1; i >= 0; i--) flip(s, stack[i]);
    return len;
}

/* ---------------- players ---------------- */
static int look_H = 0;
static int best_gain, best_first, best_len;

/* receding horizon: sequences of at most H flips, at most one of them non-merging;
 * gain = merges - idle; keep the largest gain, then the shortest */
static void dfs(St *s, int depth, int H, int idle_left, int gain, int first) {
    int ks[2];
    int c = merges(s, ks);
    for (int j = 0; j < c; j++) {
        int k = ks[j];
        int f = depth ? first : k;
        flip(s, k);
        int g = gain + 1;
        if (g > best_gain || (g == best_gain && depth + 1 < best_len)) { best_gain = g; best_first = f; best_len = depth + 1; }
        if (depth + 1 < H && s->r > 1) dfs(s, depth + 1, H, idle_left, g, f);
        flip(s, k);
    }
    if (idle_left && depth + 1 < H) {
        for (int k = 2; k <= s->n; k++) {
            if (k < s->n && !s->brk[k]) continue;
            if (c && (k == ks[0] || (c == 2 && k == ks[1]))) continue;
            int f = depth ? first : k;
            flip(s, k);
            dfs(s, depth + 1, H, idle_left - 1, gain - 1, f);
            flip(s, k);
        }
    }
}

/* randomized play (players rgr_S, rgavgK): a uniformly random glue when there is one;
 * otherwise a uniformly random run-boundary cut after which a glue is available,
 * or any run-boundary cut if there is none */
static int rand_mode = 0;
static uint64_t rgs = 1;
static inline uint64_t rgnext(void) { rgs ^= rgs << 13; rgs ^= rgs >> 7; rgs ^= rgs << 17; return rgs; }
/* Lemma T of notebook/randomized-run-game.md: the run ending at position k-1 is a trap if
 * every outer target neighbour of its bottom value is the far end (from it) of a run of
 * length at least 2; flipping the first k values then leaves no glue. */
static int trap_avoid = 0;
static int single_pref = 0;         /* rgs: among safe glues, prefer one that exposes a lone value */
static long g_forced_trap = 0;
static int is_trap_at(const St *s, int k) {          /* the run occupying positions .. k-1 */
    int n = s->n, lo = k - 1;
    while (lo > 0 && !s->brk[lo]) lo--;
    int b = s->p[k - 1];
    int ws[2] = {(b + 1) % n, (b + n - 1) % n};
    for (int j = 0; j < 2; j++) {
        int w = ws[j], pw = s->pos[w];
        if (pw >= lo && pw <= k - 1) continue;          /* inside the run itself */
        int a = pw, z = pw;                             /* w's run: positions a..z */
        while (a > 0 && !s->brk[a]) a--;
        while (z + 1 < n && !s->brk[z + 1]) z++;
        if (z == a) return 0;                           /* a single value: gluable */
        int far = (z < lo) ? a : z;                     /* above the run: far end is its top */
        if (pw != far) return 0;
    }
    return 1;
}
static int choose_random(St *s) {
    int ks[2];
    int c = merges(s, ks);
    if (c && trap_avoid) {
        int good[2], g = 0;
        for (int j = 0; j < c; j++) if (!is_trap_at(s, ks[j])) good[g++] = ks[j];
        if (g && single_pref && g == 2) {          /* prefer exposing a lone value */
            int lone[2], l = 0;
            for (int j = 0; j < 2; j++) {
                int k = good[j];
                int lone_unit = (k == 1 || s->brk[k - 1]);   /* run ending at k-1 has length 1 */
                if (lone_unit) lone[l++] = k;
            }
            if (l) return lone[rgnext() % (uint64_t)l];
        }
        if (g) return good[rgnext() % (uint64_t)g];
        g_forced_trap++;
    }
    if (c) return ks[rgnext() % (uint64_t)c];
    static int good[MAXN + 1], all[MAXN + 1];
    int ng = 0, na = 0;
    for (int k = 2; k <= s->n; k++) {
        if (k < s->n && !s->brk[k]) continue;
        all[na++] = k;
        flip(s, k);
        if (merges(s, ks)) good[ng++] = k;
        flip(s, k);
    }
    if (ng) return good[rgnext() % (uint64_t)ng];
    return all[rgnext() % (uint64_t)na];
}
static int choose(St *s) {
    int ks[2];
    if (rand_mode) return choose_random(s);
    if (look_H) {
        best_gain = -1000; best_first = -1; best_len = 99;
        dfs(s, 0, look_H, 1, 0, -1);
        if (best_first > 0 && best_gain >= 0) return best_first;
        /* nothing non-losing within the horizon: fall through to the greedy rule */
    }
    int c = merges(s, ks);
    if (c == 1) return ks[0];
    if (c == 2) {
        int a[2], ka = 0, kb = 0;
        flip(s, ks[0]); ka = chain(s, 12); flip(s, ks[0]);
        flip(s, ks[1]); kb = chain(s, 12); flip(s, ks[1]);
        (void)a;
        return kb > ka ? ks[1] : ks[0];
    }
    int best = -1, bk = s->n;
    for (int k = 2; k <= s->n; k++) {
        if (k < s->n && !s->brk[k]) continue;
        flip(s, k);
        int L = chain(s, 12);
        flip(s, k);
        if (L > best) { best = L; bk = k; }
    }
    return bk;
}

typedef struct { int len; int cut[8 * MAXN]; } Tape;
/* ---- the repair player (notebook/repair-player.md) ----
 * Glue whenever a glue exists. When the top run U is stuck, repair:
 *   U a single value z: both target neighbours of z are bottoms of long runs; lift one of
 *     them, W, and glue its old bottom value onto z;
 *   U long, v the outer target neighbour of U's bottom value b:
 *     v the bottom of a long run V: lift V and glue v onto b;
 *     v the top of a long run V: flip U alone and glue b onto v;
 *     v a single value: lift v and glue v onto b ("LGv").
 * So every wasted flip is followed by a glue across a value-edge whose gap (maximal stretch of
 * unglued value-edges, cyclically) has length at most 2, or by an LGv glue. Glues across
 * edges in gaps of length >= 3 are "good"; hence f <= 2 (r_0 - 1) - good + lgv_good + 6.
 * Modes: 0 prefer lone-lone glues, 1 avoid them, 2 no preference, 3 prefer the glue whose
 * split leaves the fewest gaps of length 1 or 2. Ties: avoid exposing a trap, then random. */
static int edge_glued(const St *s, int e) {          /* value-edge (e, e+1 mod n) */
    int d = s->pos[e] - s->pos[(e + 1) % s->n];
    return d == 1 || d == -1;
}
static int gap_len(const St *s, int e) {
    int n = s->n, L = 1;
    for (int j = 1; j < n && !edge_glued(s, ((e - j) % n + n) % n); j++) L++;
    for (int j = 1; j < n && L < n && !edge_glued(s, (e + j) % n); j++) L++;
    return L;
}
static int edge_of(int a, int b, int n) { return ((b - a + n) % n == 1) ? a : b; }
/* number of gaps of length 1 or 2 left by gluing edge e inside its gap */
static int split_bad(const St *s, int e) {
    int n = s->n, l = 0, r = 0;
    for (int j = 1; j < n && !edge_glued(s, ((e - j) % n + n) % n); j++) l++;
    for (int j = 1; j < n && !edge_glued(s, (e + j) % n); j++) r++;
    if (l + r + 1 >= n) return 0;
    return (l == 1 || l == 2) + (r == 1 || r == 2);
}
static inline int gpot(int L) { return L <= 0 ? 0 : (L - 1) / 2; }
/* change of sum g over gaps when gluing edge e (inside its gap) */
static int dgpot(const St *s, int e) {
    int n = s->n, l = 0, r = 0;
    for (int j = 1; j < n && !edge_glued(s, ((e - j) % n + n) % n); j++) l++;
    for (int j = 1; j < n && !edge_glued(s, (e + j) % n); j++) r++;
    if (l + r + 1 >= n) return gpot(n - 1);          /* first glue on an unglued cycle: see notes */
    return gpot(l) + gpot(r) - gpot(l + r + 1);
}
/* 1 if the top run of s is stuck and its repair is costly (a long run whose bottom value's
 * outer neighbour is a single value in a gap of odd length >= 3), else 0 */
static int costly_stuck(St *s) {
    int ks[2], n = s->n;
    if (s->r <= 1 || merges(s, ks)) return 0;
    int z = 0;
    while (z + 1 < n && !s->brk[z + 1]) z++;
    if (z == 0) return 0;
    int b = s->p[z], v = (b + 1) % n;
    if (s->pos[v] == z - 1) v = (b + n - 1) % n;
    int pv = s->pos[v];
    int lone = (pv == 0 || s->brk[pv]) && (pv + 1 >= n || s->brk[pv + 1]);
    if (!lone) return 0;
    int gl = gap_len(s, edge_of(b, v, n));
    return gl >= 3 && (gl & 1);
}
typedef struct { long good, bad, lgv_good, waste, t, ll, lgv_odd, psi_loss, pnat, pst, sum, badsplit, restarts, lone_stall, stall_first, repay, repaid_any; } RepStat;
/* after a glue: is the new top run long with its top value facing a junction? Returns 1 if the
 * junction can be glued next (a natural presentation), 2 if the top is stuck, 0 otherwise */
static int junction_presentation(const St *s) {
    int n = s->n;
    if (n < 2 || s->brk[1]) return 0;                    /* the top run is a single value */
    int x = s->p[0], w = (x + 1) % n;
    if (s->pos[w] == 1) w = (x + n - 1) % n;
    int pw = s->pos[w], a = pw, z = pw;
    while (a > 0 && !s->brk[a]) a--;
    while (z + 1 < n && !s->brk[z + 1]) z++;
    if (a == z) return 0;                                /* a single value: an end glue */
    return pw == a ? 1 : 2;                              /* w is an end; at the top: gluable */
}
/* the best total of step values over sequences of at most D flips at run boundaries that
 * end with a glue: a wasted flip counts -1, a bad glue +1, a good glue 1 + (change of the
 * sum of g); a sequence of total >= 0 repairs for free in the global accounting */
static int scan_hist[16], g_scan_depth = 0;
static int best_dphi(St *s, int D, int cur, int best) {
    int n = s->n;
    if (D == 0) return best;
    for (int pass = 0; pass < 2; pass++)
    for (int k = 2; k <= n; k++) {
        if (k < n && !s->brk[k]) continue;
        int glue = k < n && tadj(s->p[0], s->p[k], n), v;
        if (glue != (pass == 0)) continue;
        if (glue) {
            int e = edge_of(s->p[0], s->p[k], n), gl = gap_len(s, e);
            v = gl <= 2 ? 1 : (gl >= n ? 1 : 1 + dgpot(s, e));
        } else v = -1;
        if (cur + v + (D - 1) <= best && !(glue && cur + v > best)) continue;
        flip(s, k);
        int c2 = cur + v;
        if (glue && c2 > best) best = c2;
        if (D > 1 && c2 + (D - 1) > best) best = best_dphi(s, D - 1, c2, best);
        flip(s, k);
    }
    return best;
}
/* best_seq: like best_dphi, but records the flips of a best sequence in seq (length *len) */
static int bs_best, bs_len, bs_seq[16], cur_seq[16];
static void best_seq_rec(St *s, int D, int depth, int cur) {
    int n = s->n;
    for (int pass = 0; pass < 2; pass++)
    for (int k = 2; k <= n; k++) {
        if (k < n && !s->brk[k]) continue;
        int glue = k < n && tadj(s->p[0], s->p[k], n), v;
        if (glue != (pass == 0)) continue;
        if (glue) {
            int e = edge_of(s->p[0], s->p[k], n), gl = gap_len(s, e);
            v = gl <= 2 ? 1 : (gl >= n ? 1 : 1 + dgpot(s, e));
        } else v = -1;
        int c2 = cur + v;
        if (c2 + (D - 1) <= bs_best && !(glue && c2 > bs_best)) continue;
        cur_seq[depth] = k;
        flip(s, k);
        if (glue && c2 > bs_best) { bs_best = c2; bs_len = depth + 1; memcpy(bs_seq, cur_seq, sizeof(int) * (depth + 1)); }
        if (D > 1 && c2 + (D - 1) > bs_best) best_seq_rec(s, D - 1, depth + 1, c2);
        flip(s, k);
    }
}
/* the never-losing player: glue by the parity rule (ties: avoid traps, random); when stuck,
 * the shortest sequence of at most DMAX flips with total >= 0, else the best of DMAX flips */
typedef struct { long t, waste, loss, worst_d, long_rep; } NLStat;
static long nl_dhist[16], nl_allodd[16];
static int all_gaps_odd(const St *s) {
    int n = s->n, L = 0, start = -1;
    for (int e = 0; e < n; e++) if (edge_glued(s, e)) { start = e; break; }
    if (start < 0) return 0;
    for (int i = 1; i <= n; i++) {
        int e = (start + i) % n;
        if (!edge_glued(s, e)) L++;
        else { if (L && !(L & 1)) return 0; L = 0; }
    }
    return 1;
}
static void nl_play(const int *P, int n, uint64_t seed, int dmax, NLStat *st, Tape *tape, double *psi) {
    static St s;
    init_state(&s, P, n);
    rgs = 0x9E3779B97F4A7C15ULL * (seed + 1);
    for (int i = 0; i < 8; i++) rgnext();
    memset(st, 0, sizeof *st);
    if (tape) tape->len = 0;
    double total = 0;
    while (s.r > 1 && st->t < 4 * n) {
        int ks[2], c = merges(&s, ks);
        if (c) {
            int best = -1000000, k = ks[0], bv = 0;
            for (int j = 0; j < c; j++) {
                int e = edge_of(s.p[0], s.p[ks[j]], n), gl = gap_len(&s, e);
                int v = gl <= 2 ? 1 : (gl >= n ? 1 : 1 + dgpot(&s, e));
                int sc = (v * 4 + 2 * !is_trap_at(&s, ks[j])) * 4 + (int)(rgnext() % 4);
                if (sc > best) { best = sc; k = ks[j]; bv = v; }
            }
            total += bv; if (bv < 0) st->loss -= bv;
            if (tape) tape->cut[tape->len++] = k;
            flip(&s, k); st->t++;
            continue;
        }
        int D;
        for (D = 1; D <= dmax; D++) { bs_best = -100; bs_len = 0; best_seq_rec(&s, D, 0, 0); if (bs_best >= 0) break; }
        if (getenv("NLTRACE") && D >= 3 && D <= dmax) {
            /* describe the sequence: for each flip, glue value or waste, and the role of the run
             * lifted by the first flip relative to the stuck top run U */
            int z = 0; while (z + 1 < n && !s.brk[z + 1]) z++;
            int x = s.p[0], b = s.p[z], k0 = bs_seq[0];
            int last = s.p[k0 - 1];
            int w = (x + 1) % n; if (z > 0 && s.pos[w] == 1) w = (x + n - 1) % n;
            int v = (b + 1) % n; if (z > 0 && s.pos[v] == z - 1) v = (b + n - 1) % n;
            const char *role = k0 == z + 1 ? "U alone" : (last == v ? "lift v" : (s.pos[w] == k0 - 1 ? "lift W" : "other"));
            printf("D=%d |U|=%d x=%d w=%d first=%s values:", D, z + 1, x, w, role);
            static St c; c = s;
            for (int i = 0; i < bs_len; i++) {
                int k = bs_seq[i], gl = k < n && tadj(c.p[0], c.p[k], n);
                if (gl) { int e = edge_of(c.p[0], c.p[k], n), g2 = gap_len(&c, e);
                          printf(" %+d(gap %d%s)", g2 <= 2 ? 1 : (g2 >= n ? 1 : 1 + dgpot(&c, e)), g2,
                                 e == edge_of(x, w, n) ? ", same junction" : ""); }
                else printf(" -1");
                flip(&c, k);
            }
            printf("\n");
        }
        nl_dhist[D > dmax ? dmax + 1 : D]++;
        if (all_gaps_odd(&s)) nl_allodd[D > dmax ? dmax + 1 : D]++;
        if (D > dmax) D = dmax;
        if (D > st->worst_d) st->worst_d = D;
        if (D >= 3) st->long_rep++;
        if (bs_best < 0) st->loss -= bs_best;
        total += bs_best;
        for (int i = 0; i < bs_len; i++) {
            int k = bs_seq[i];
            int glue = k < n && tadj(s.p[0], s.p[k], n);
            if (!glue) st->waste++;
            if (tape) tape->cut[tape->len++] = k;
            flip(&s, k); st->t++;
        }
    }
    if (psi) *psi = total;
}
/* K-safety: is there a sequence of flips at run boundaries along which the running total of
 * step values never drops below -1, and which reaches a total >= 0 at a glue, or contains K
 * glues, or ends the play (one run)? A player that always plays such a sequence loses at
 * most one point per K glues. depth caps the number of flips. */
static long ks_nodes;
static int ksafe_rec(St *s, int K, int tot, int glues, int depth) {
    int n = s->n;
    if (s->r <= 1 || glues >= K) return 1;
    if (depth == 0 || ++ks_nodes > 4000000) return 0;
    for (int k = 2; k <= n; k++) {
        if (k < n && !s->brk[k]) continue;
        int glue = k < n && tadj(s->p[0], s->p[k], n), v;
        if (glue) {
            int e = edge_of(s->p[0], s->p[k], n), gl = gap_len(s, e);
            v = gl <= 2 ? 1 : (gl >= n ? 1 : 1 + dgpot(s, e));
        } else v = -1;
        if (tot + v < -1) continue;
        if (glue && tot + v >= 0 && tot < 0) return 1;      /* paid back */
        if (glue && tot + v >= 0 && glues == 0 && tot >= 0) return 1;
        flip(s, k);
        int ok = ksafe_rec(s, K, tot + v, glues + glue, depth - 1);
        flip(s, k);
        if (ok) return 1;
    }
    return 0;
}
static int ksafe(St *s, int K, int depth) { ks_nodes = 0; return ksafe_rec(s, K, 0, 0, depth); }
/* generalized: the running total may dip to -CMAX; a block may end once its total is >= 0
 * (after at least one glue), or once it holds at least K glues per point lost, or at the end
 * of the play. A player playing such blocks loses at most one point per K glues. */
static int ks_cmax = 3;
static int ksafe2_rec(St *s, int K, int tot, int glues, int depth) {
    int n = s->n;
    if (s->r <= 1) return 1;
    if (tot < 0 && glues >= K * (-tot)) return 1;
    if (tot >= 0 && glues > 0) return 1;
    if (depth == 0 || ++ks_nodes > 4000000) return 0;
    for (int pass = 0; pass < 2; pass++)
    for (int k = 2; k <= n; k++) {
        if (k < n && !s->brk[k]) continue;
        int glue = k < n && tadj(s->p[0], s->p[k], n), v;
        if (glue != (pass == 0)) continue;
        if (glue) {
            int e = edge_of(s->p[0], s->p[k], n), gl = gap_len(s, e);
            v = gl <= 2 ? 1 : (gl >= n ? 1 : 1 + dgpot(s, e));
        } else v = -1;
        if (tot + v < -ks_cmax) continue;
        flip(s, k);
        int ok = ksafe2_rec(s, K, tot + v, glues + glue, depth - 1);
        flip(s, k);
        if (ok) return 1;
    }
    return 0;
}
static int ksafe2(St *s, int K, int depth) { ks_nodes = 0; return ksafe2_rec(s, K, 0, 0, depth); }
static int kb_seq[64], kb_len, kb_cur[64];
static int kblock_rec(St *s, int K, int tot, int glues, int depth, int d) {
    int n = s->n;
    if (s->r <= 1 || (tot < 0 && glues >= K * (-tot)) || (tot >= 0 && glues > 0)) {
        kb_len = d; memcpy(kb_seq, kb_cur, sizeof(int) * d); return 1;
    }
    if (depth == 0 || ++ks_nodes > 4000000) return 0;
    for (int pass = 0; pass < 2; pass++)
    for (int k = 2; k <= n; k++) {
        if (k < n && !s->brk[k]) continue;
        int glue = k < n && tadj(s->p[0], s->p[k], n), v;
        if (glue != (pass == 0)) continue;
        if (glue) {
            int e = edge_of(s->p[0], s->p[k], n), gl = gap_len(s, e);
            v = gl <= 2 ? 1 : (gl >= n ? 1 : 1 + dgpot(s, e));
        } else v = -1;
        if (tot + v < -ks_cmax) continue;
        kb_cur[d] = k;
        flip(s, k);
        int ok = kblock_rec(s, K, tot + v, glues + glue, depth - 1, d + 1);
        flip(s, k);
        if (ok) return 1;
    }
    return 0;
}
typedef struct { long t, waste, loss, kblocks, unsafe; } KSStat;
static void ks_play(const int *P, int n, uint64_t seed, int dmax, int K, KSStat *st, Tape *tape) {
    static St s;
    init_state(&s, P, n);
    rgs = 0x9E3779B97F4A7C15ULL * (seed + 1);
    for (int i = 0; i < 8; i++) rgnext();
    memset(st, 0, sizeof *st);
    if (tape) tape->len = 0;
    while (s.r > 1 && st->t < 4 * n) {
        int ks[2], c = merges(&s, ks), seq[64], len = 0, tot = 0;
        if (c) {
            int best = -1000000, k = ks[0];
            for (int j = 0; j < c; j++) {
                int e = edge_of(s.p[0], s.p[ks[j]], n), gl = gap_len(&s, e);
                int v = gl <= 2 ? 1 : (gl >= n ? 1 : 1 + dgpot(&s, e));
                int sc = (v * 4 + 2 * !is_trap_at(&s, ks[j])) * 4 + (int)(rgnext() % 4);
                if (sc > best) { best = sc; k = ks[j]; }
            }
            seq[len++] = k;
        } else {
            int D;
            for (D = 1; D <= dmax; D++) { bs_best = -100; bs_len = 0; best_seq_rec(&s, D, 0, 0); if (bs_best >= 0) break; }
            if (D <= dmax) { len = bs_len; memcpy(seq, bs_seq, sizeof(int) * len); }
            else {
                ks_nodes = 0;
                if (kblock_rec(&s, K, 0, 0, 3 * K, 0)) { len = kb_len; memcpy(seq, kb_seq, sizeof(int) * len); st->kblocks++; }
                else { st->unsafe++; bs_best = -100; best_seq_rec(&s, dmax, 0, 0); len = bs_len; memcpy(seq, bs_seq, sizeof(int) * len); }
            }
        }
        for (int i = 0; i < len; i++) {
            int k = seq[i], glue = k < n && tadj(s.p[0], s.p[k], n), v;
            if (glue) { int e = edge_of(s.p[0], s.p[k], n), gl = gap_len(&s, e); v = gl <= 2 ? 1 : (gl >= n ? 1 : 1 + dgpot(&s, e)); }
            else { v = -1; st->waste++; }
            tot += v;
            if (tape) tape->cut[tape->len++] = k;
            flip(&s, k); st->t++;
        }
        if (tot < 0) st->loss -= tot;
    }
}
/* greedy continuation after a first flip already made (running total tot): glue by value then
 * trap avoidance; when stuck, a free one-waste repair (lift then a glue worth +1) if any, else
 * a second debt point via the whole-stack flip if the debt allows; success as in K-safety */
static int greedy_block(St *s, int K, int tot, int maxsteps) {
    int n = s->n, glues = 0, steps = 0;
    static int undo[256]; int nu = 0, ok = 0;
    while (steps < maxsteps && nu < 250) {
        if (s->r <= 1 || (tot < 0 && glues >= K * (-tot)) || (tot >= 0 && glues > 0)) { ok = 1; break; }
        int ks[2], c = merges(s, ks), k = -1, v = -1;
        if (c) {
            int best = -1000;
            for (int j = 0; j < c; j++) {
                int e = edge_of(s->p[0], s->p[ks[j]], n), gl = gap_len(s, e);
                int vv = gl <= 2 ? 1 : (gl >= n ? 1 : 1 + dgpot(s, e));
                int sc = vv * 4 + 2 * !is_trap_at(s, ks[j]);
                if (sc > best) { best = sc; k = ks[j]; v = vv; }
            }
            if (v < 0 && tot + v < -ks_cmax) break;
            glues++;
        } else {
            /* free repair: a lift followed by a glue worth +1 */
            int fk = -1;
            for (int kk = 2; kk <= n && fk < 0; kk++) {
                if (kk < n && !s->brk[kk]) continue;
                flip(s, kk);
                int ks2[2], c2 = merges(s, ks2);
                for (int j = 0; j < c2; j++) {
                    int e2 = edge_of(s->p[0], s->p[ks2[j]], n), gl2 = gap_len(s, e2);
                    int vv = gl2 <= 2 ? 1 : (gl2 >= n ? 1 : 1 + dgpot(s, e2));
                    if (vv >= 1) { fk = kk; break; }
                }
                flip(s, kk);
            }
            if (fk >= 0) k = fk;
            else if (tot - 1 >= -ks_cmax) k = n;          /* take a new debt point */
            else break;
            v = -1;
        }
        tot += v; flip(s, k); undo[nu++] = k; steps++;
    }
    while (nu > 0) flip(s, undo[--nu]);
    return ok;
}
/* the reset player: glue by value (parity), ties avoid traps then random; when stuck, a free
 * repair (a lift followed by a glue worth +1) if one exists, else flip the whole stack.
 * Returns the number of whole-stack flips (resets); *phi gets the total of step values. */
static int g_rs_track = 0, g_rs_n = 0, g_rs_edge[4 * MAXN], g_rs_how[MAXN];
static char g_ev[8 * MAXN]; static int g_nev = 0;
static long reset_play(const int *P, int n, uint64_t seed, long *flips, long *phi, Tape *tape) {
    static St s;
    init_state(&s, P, n);
    rgs = 0x9E3779B97F4A7C15ULL * (seed + 1);
    for (int i = 0; i < 8; i++) rgnext();
    long resets = 0, t = 0, tot = 0;
    if (tape) tape->len = 0;
    int forced = -1, last_reset = 0, in_repair = 0;
    if (g_rs_track) { g_rs_n = 0; memset(g_rs_how, 0, sizeof g_rs_how); }
    g_nev = 0;
    while (s.r > 1 && t < 6 * n) {
        int ks[2], c = merges(&s, ks), k = -1;
        if (c) {
            int best = -1000;
            for (int j = 0; j < c; j++) {
                if (forced >= 0 && s.p[ks[j]] != forced) continue;
                int e = edge_of(s.p[0], s.p[ks[j]], n), gl = gap_len(&s, e);
                int vv = gl <= 2 ? 1 : (gl >= n ? 1 : 1 + dgpot(&s, e));
                int sc = (vv * 4 + 2 * !is_trap_at(&s, ks[j])) * 4 + (int)(rgnext() % 4);
                if (sc > best) { best = sc; k = ks[j]; }
            }
            forced = -1;
        } else {
            int fk = -1, ft = -1;
            for (int kk = 2; kk <= n && fk < 0; kk++) {
                if (kk < n && !s.brk[kk]) continue;
                flip(&s, kk);
                int ks2[2], c2 = merges(&s, ks2);
                for (int j = 0; j < c2; j++) {
                    int e2 = edge_of(s.p[0], s.p[ks2[j]], n), gl2 = gap_len(&s, e2);
                    int vv = gl2 <= 2 ? 1 : (gl2 >= n ? 1 : 1 + dgpot(&s, e2));
                    if (vv >= 1) { fk = kk; ft = s.p[ks2[j]]; break; }
                }
                flip(&s, kk);
            }
            if (fk >= 0) { k = fk; forced = ft; }
            else if (last_reset) {
                /* never two resets in a row: lift a random run that is not a trap */
                int cand[MAXN], cc = 0, all[MAXN], ca = 0;
                for (int kk = 2; kk < n; kk++) {
                    if (!s.brk[kk]) continue;
                    all[ca++] = kk;
                    if (!is_trap_at(&s, kk)) cand[cc++] = kk;
                }
                k = cc ? cand[rgnext() % (uint64_t)cc] : (ca ? all[rgnext() % (uint64_t)ca] : n);
                resets++; if (g_nev < 8 * MAXN - 1) g_ev[g_nev++] = 'L';
            }
            else {
                k = n; resets++; if (g_nev < 8 * MAXN - 1) g_ev[g_nev++] = 'R';
                if (g_rs_track) {
                    int x = s.p[0], z = 0; while (z + 1 < n && !s.brk[z + 1]) z++;
                    int w = (x + 1) % n; if (z > 0 && s.pos[w] == 1) w = (x + n - 1) % n;
                    g_rs_edge[g_rs_n++] = edge_of(x, w, n);
                }
            }
        }
        int glue = k < n && tadj(s.p[0], s.p[k], n);
        if (glue) {
            int e = edge_of(s.p[0], s.p[k], n), gl = gap_len(&s, e);
            int vv = gl <= 2 ? 1 : (gl >= n ? 1 : 1 + dgpot(&s, e));
            tot += vv;
            if (g_rs_track) g_rs_how[e] = (forced >= 0 || in_repair) ? 2 : 1;   /* 1 natural, 2 repair */
            if (vv >= 1 && g_nev < 8 * MAXN - 1) g_ev[g_nev++] = in_repair ? 'F' : 'N';
            if (vv < 0 && g_nev < 8 * MAXN - 1) g_ev[g_nev++] = '-';
        }
        else tot -= 1;
        in_repair = (!glue && c == 0 && forced >= 0);
        last_reset = (!glue && forced < 0 && !c);
        if (tape) tape->cut[tape->len++] = k;
        flip(&s, k); t++;
    }
    if (s.r > 1) { fprintf(stderr, "reset player did not finish\n"); tot -= 10 * n; }
    if (flips) *flips = t;
    if (phi) *phi = tot;
    return resets;
}
/* 2 (r_0 - 1) - Phi_start (section 7), with Phi counted from the first glue for a stack without
 * adjacencies: Theorem C gives f <= start_cost + (coin loss) + 7 */
static double start_cost(const int *P, int n) {
    static St s0;
    init_state(&s0, P, n);
    if (s0.r == n) return 2.0 * (n - 1) - (1 + gpot(n - 1));
    int start = -1;
    for (int e = 0; e < n; e++) if (edge_glued(&s0, e)) { start = e; break; }
    long phi = 0; int L = 0;
    for (int i = 1; i <= n; i++) {
        int e = (start + i) % n;
        if (!edge_glued(&s0, e)) L++;
        else { phi += gpot(L); L = 0; }
    }
    return 2.0 * (s0.r - 1) - phi;
}
/* Section 20, Lemma H. A value-edge {a, b} is "valuable" if gluing it is worth at least +1:
 * it lies in a gap of length 1 or 2, or it is an end edge of a gap of even length >= 4.
 * free_repair_exists: some flip at a run boundary is followed by a glue across a valuable edge.
 * hostile_by_lemma: every valuable edge has its endpoint in the upper of its two runs at the top
 * of that run, and that run is long. Lemma H says the two agree at every stuck position. */
static int free_repair_exists(St *s) {
    int n = s->n;
    for (int kk = 2; kk <= n; kk++) {
        if (kk < n && !s->brk[kk]) continue;
        flip(s, kk);
        int ks2[2], c2 = merges(s, ks2), ok = 0;
        for (int j = 0; j < c2 && !ok; j++) {
            int e2 = edge_of(s->p[0], s->p[ks2[j]], n), gl2 = gap_len(s, e2);
            ok = gl2 <= 2 || (gl2 < n && !(gl2 & 1) && dgpot(s, e2) == 0);
        }
        flip(s, kk);
        if (ok) return 1;
    }
    return 0;
}
static int valuable_edge(const St *s, int e) {
    int n = s->n;
    if (edge_glued(s, e)) return 0;
    int L = gap_len(s, e);
    if (L >= n) return 0;
    if (L <= 2) return 1;
    if (L & 1) return 0;
    return edge_glued(s, (e + n - 1) % n) || edge_glued(s, (e + 1) % n);   /* an end edge */
}
static int hostile_by_lemma(const St *s) {
    int n = s->n;
    for (int e = 0; e < n; e++) {
        if (!valuable_edge(s, e)) continue;
        int a = e, b = (e + 1) % n, pa = s->pos[a], pb = s->pos[b];
        int up = pa < pb ? pa : pb;                      /* the endpoint in the upper run */
        int top = (up == 0 || s->brk[up]);              /* top of its run */
        int lone = top && (up + 1 >= n || s->brk[up + 1]);
        if (!top || lone) return 0;
    }
    return 1;
}
static void repair_play(const int *P, int n, uint64_t seed, int mode, RepStat *st, Tape *tape) {
    /* st->lgv_good counts "uncharged" wasted flips: in each repair sequence, the wasted flips
     * minus one if the glue that ends it is bad. So waste <= bad + lgv_good, and
     * f <= 2 (r_0 - 1) - good + lgv_good + 6. psi_loss: total decrease of
     * good - lgv_good + sum_gaps g(L), g(L) = floor((L - 1) / 2). */
    static St s;
    init_state(&s, P, n);
    rgs = 0x9E3779B97F4A7C15ULL * (seed + 1);
    for (int i = 0; i < 8; i++) rgnext();
    memset(st, 0, sizeof *st);
    if (tape) tape->len = 0;
    int forced = -1, pending = -1, seqw = 0, glues_since_restart = -1000, just_restarted = 0, restarted_now = 0,
        last_was_waste = 0;
    while (s.r > 1 && st->t < 4 * n) {
        int ks[2], c = merges(&s, ks), k = -1, repair = 0;
        if (pending >= 0) {
            k = s.pos[pending] + 1; pending = -1; repair = 1;
        } else if (forced >= 0) {
            for (int j = 0; j < c; j++) if (s.p[ks[j]] == forced) k = ks[j];
            if (k < 0) { fprintf(stderr, "repair glue missing\n"); exit(3); }
        } else if (c && mode == 10 && rgnext() % 10 == 0) {
            k = ks[rgnext() % (uint64_t)c];
        } else if (c) {
            int best = -1000000; k = ks[0];
            for (int j = 0; j < c; j++) {
                int x = s.p[0], y = s.p[ks[j]];
                int xl = (n == 1 || s.brk[1]), ylone = (ks[j] + 1 >= n || s.brk[ks[j] + 1]);
                int ll = xl && ylone, e = edge_of(x, y, n);
                int sc = 0;
                if (mode == 0) sc = 4 * ll;
                else if (mode == 1) sc = 4 * !ll;
                else if (mode == 3 || mode == 6) sc = 4 * (2 - split_bad(&s, e));
                else if (mode == 7 || mode == 12 || mode == 14 || mode == 17) sc = 0;
                else if (mode == 4 || mode == 5 || mode == 11 || mode == 13 || mode == 15 || mode == 16) sc = 4 * (dgpot(&s, e) + 2);
                else if (mode == 8 || mode == 9 || mode == 10) {
                    int gl = gap_len(&s, e), d = gl >= n ? 0 : (gl >= 3 ? 1 + dgpot(&s, e) : 0);
                    flip(&s, ks[j]); int cst = costly_stuck(&s); flip(&s, ks[j]);
                    sc = 4 * (d - cst + 3);
                }
                sc += 2 * !is_trap_at(&s, ks[j]);
                sc = sc * 4 + (int)(rgnext() % 4);
                if (sc > best) { best = sc; k = ks[j]; }
            }
        } else {
            int z = 0;
            while (z + 1 < n && !s.brk[z + 1]) z++;
            int x = s.p[0];
            repair = 1; seqw = 0;
            int found = 0;
            if (mode == 9 || mode == 10 || mode == 11 || mode == 12) {
                /* look for a free repair: one wasted flip, then a glue that is bad (gap <= 2)
                 * or an end glue in a gap of even length; random among those found */
                static int fk[MAXN + 1], ft[MAXN + 1];
                int nf = 0;
                for (int kk = z + 1; kk <= n; kk++) {
                    if (kk < n && !s.brk[kk]) continue;
                    flip(&s, kk);
                    int ks2[2], c2 = merges(&s, ks2);
                    for (int j = 0; j < c2; j++) {
                        int e2 = edge_of(s.p[0], s.p[ks2[j]], n), gl2 = gap_len(&s, e2);
                        int fr = gl2 <= 2 || (gl2 < n && !(gl2 & 1) && dgpot(&s, e2) == 0);
                        if (fr) { fk[nf] = kk; ft[nf] = s.p[ks2[j]]; nf++; }
                    }
                    flip(&s, kk);
                }
                if (nf) { int q = (int)(rgnext() % (uint64_t)nf); k = fk[q]; forced = ft[q]; found = 1; }
                else if (mode >= 11) {
                    /* random restart: lift a uniformly random run after which a glue exists */
                    static int rk[MAXN + 1], ak[MAXN + 1];
                    int nr = 0, na = 0;
                    for (int kk = z + 1; kk <= n; kk++) {
                        if (kk < n && !s.brk[kk]) continue;
                        ak[na++] = kk;
                        flip(&s, kk);
                        int ks2[2];
                        if (merges(&s, ks2)) rk[nr++] = kk;
                        flip(&s, kk);
                    }
                    k = nr ? rk[rgnext() % (uint64_t)nr] : ak[rgnext() % (uint64_t)na];
                    forced = -1; found = 1; st->restarts++; st->lgv_good++;
                }
                else if (g_scan_depth) {
                    int b = best_dphi(&s, g_scan_depth, 0, -100);
                    scan_hist[b < -7 ? 0 : (b > 7 ? 15 : b + 8)]++;
                }
            }
            if (mode >= 13 && mode <= 15) {
                /* pure random restart (modes 13: parity glues, 14: random glues): at every
                 * stuck position lift a uniformly random run after which a glue exists. Mode 15
                 * (section 16): half the time, cut instead between the two runs of a junction
                 * whose runs are at most three runs apart, to mix the junctions that uniform
                 * cuts rarely reach */
                static int rk[MAXN + 1], ak[MAXN + 1], ck[MAXN + 1], runend[MAXN + 1], runidx[MAXN];
                int nr = 0, na = 0, nc = 0, nrun = 0;
                for (int i = 0; i < n; i++) { if (i > 0 && s.brk[i]) nrun++; runidx[i] = nrun; }
                for (int i = 0; i < n; i++) if (i + 1 == n || s.brk[i + 1]) runend[runidx[i]] = i + 1;
                static char between[MAXN + 1];
                if (mode == 15) {
                    memset(between, 0, n + 1);
                    for (int v = 0; v < n; v++) {
                        int u = (v + 1) % n, pv = s.pos[v], pu = s.pos[u];
                        int iv = runidx[pv], iu = runidx[pu];
                        if (iv == iu) continue;
                        int lv = (pv == 0 || s.brk[pv]) && (pv + 1 >= n || s.brk[pv + 1]);
                        int lu = (pu == 0 || s.brk[pu]) && (pu + 1 >= n || s.brk[pu + 1]);
                        if (lv || lu) continue;                       /* both runs long */
                        int ev = (pv == 0 || s.brk[pv]) || (pv + 1 >= n || s.brk[pv + 1]);
                        int eu = (pu == 0 || s.brk[pu]) || (pu + 1 >= n || s.brk[pu + 1]);
                        if (!ev || !eu) continue;                      /* both ends */
                        int lo = iv < iu ? iv : iu, hi = iv < iu ? iu : iv;
                        if (hi - lo > 3) continue;
                        for (int q = lo; q < hi; q++) between[runend[q]] = 1;
                    }
                }
                for (int kk = z + 1; kk <= n; kk++) {
                    if (kk < n && !s.brk[kk]) continue;
                    ak[na++] = kk;
                    flip(&s, kk);
                    int ks2[2];
                    if (merges(&s, ks2)) { rk[nr++] = kk; if (mode == 15 && between[kk]) ck[nc++] = kk; }
                    flip(&s, kk);
                }
                if (mode == 15 && nc && (rgnext() & 1)) k = ck[rgnext() % (uint64_t)nc];
                else k = nr ? rk[rgnext() % (uint64_t)nr] : ak[rgnext() % (uint64_t)na];
                forced = -1; found = 1; st->restarts++; st->lgv_good++; restarted_now = 1;
                if (z == 0) st->lone_stall++;
                if (glues_since_restart == 1) st->stall_first++;
                glues_since_restart = 0;
            }
            if (found) {
            } else if (mode >= 16 && z > 0) {
                /* modes 16 (parity glues) and 17 (random glues), section 17: glue the junction
                 * of every stuck long top run at once (flip it alone, lift the blocker, glue),
                 * so that each junction stalls at most once */
                int w = (x + 1) % n;
                if (s.pos[w] == 1) w = (x + n - 1) % n;
                k = z + 1; pending = w; forced = x;
            } else if (z == 0) {
                int w = (rgnext() & 1) ? (x + 1) % n : (x + n - 1) % n;
                k = s.pos[w] + 1; forced = x;
            } else {
                int b = s.p[z];
                int v = (b + 1) % n;
                if (s.pos[v] == z - 1) v = (b + n - 1) % n;
                int pv = s.pos[v], va = pv, vz = pv;
                while (va > 0 && !s.brk[va]) va--;
                while (vz + 1 < n && !s.brk[vz + 1]) vz++;
                if (va == vz) {
                    int gl = gap_len(&s, edge_of(b, v, n));
                    int costly = gl >= 3 && (gl & 1);
                    if ((mode == 5 || mode == 6 || mode >= 7) && costly) {
                        /* junction fix: flip U alone, lift the blocker W of x, glue w onto x */
                        int w = (x + 1) % n;
                        if (s.pos[w] == 1) w = (x + n - 1) % n;
                        k = z + 1; pending = w; forced = x;
                    } else { k = pv + 1; forced = b; }
                }
                else if (pv == vz) { k = vz + 1; forced = b; }
                else { k = z + 1; forced = v; }
            }
            if (getenv("REPTRACE")) {
                printf("t=%ld r=%d stuck top run len %d:", st->t, s.r, z + 1);
                for (int i = 0; i <= z && i < 12; i++) printf(" %d", s.p[i]);
                printf("  -> %s cut %d\n", pending >= 0 ? "junction fix" : "repair", k);
            }
        }
        int glue = (k < n && s.brk[k] && tadj(s.p[0], s.p[k], n));
        if (glue) {
            int e = edge_of(s.p[0], s.p[k], n), gl = gap_len(&s, e);
            int xl = (n == 1 || s.brk[1]), ylone = (k + 1 >= n || s.brk[k + 1]);
            if (xl && ylone) st->ll++;
            int dg = (gl >= n) ? 0 : dgpot(&s, e);
            int good = gl >= 3, final = (forced >= 0 && pending < 0 && s.p[k] == forced) || (!repair && forced < 0);
            if (good) st->good++; else st->bad++;
            long unch = 0;
            if (forced >= 0 && final) { unch = good ? seqw : (seqw > 0 ? seqw - 1 : 0); seqw = 0; forced = -1; }
            st->lgv_good += unch;
            long dpsi = good - unch + dg;
            if (dpsi < 0) st->psi_loss -= dpsi;
            if (unch && dg < 0) st->lgv_odd++;
            st->sum += gl <= 2 ? 1 : (gl >= n ? 1 : 1 + dg);
            if (just_restarted && (gl <= 2 || gl >= n || 1 + dg >= 1)) st->repay++;
            if (last_was_waste && (gl <= 2 || gl >= n || 1 + dg >= 1)) st->repaid_any++;
            if (gl >= 3 && gl < n && 1 + dg < 0) st->badsplit++;
        } else {
            st->waste++; seqw++; st->sum--;
        }
        if (tape) tape->cut[tape->len++] = k;
        flip(&s, k); st->t++;
        if (glue) { int jp = junction_presentation(&s); if (jp == 1) st->pnat++; else if (jp == 2) st->pst++; glues_since_restart++; }
        just_restarted = (!glue && restarted_now);
        restarted_now = 0;
        last_was_waste = !glue;
    }
    if (st->waste > st->bad + st->lgv_good + 1) { fprintf(stderr, "repair bound violated\n"); exit(4); }
}

/* ---- Section 21: mode 11 as a game ----
 * m11_moves lists what mode 11 may do next at s, with the probability its coins give each move:
 * a glue (one cut), a free repair (a wasted lift, then its glue across a valuable edge) or, at a
 * fully hostile position, a random restart (a wasted lift; the glue after it is the next move).
 * Replaying the moves with these probabilities is mode 11; letting an adversary choose them
 * instead tests whether fully hostile positions can be forced whatever the coins do. */
typedef struct { int k1, k2, restart; double pr; } M11Move;
/* section 30: ALLRESTART=1 makes the restart at a fully hostile position uniform over every run
 * boundary, traps included (lifts after which no glue exists) */
static int m11_all_restarts = 0;
static int m11_moves(St *s, M11Move *mv) {
    int n = s->n, ks[2], c = merges(s, ks), m = 0;
    if (c) {
        int sc[2];
        for (int j = 0; j < c; j++)
            sc[j] = 4 * (dgpot(s, edge_of(s->p[0], s->p[ks[j]], n)) + 2) + 2 * !is_trap_at(s, ks[j]);
        if (c == 1 || sc[0] != sc[1]) {
            mv[0] = (M11Move){ks[c == 2 && sc[1] > sc[0]], 0, 0, 1.0};
            return 1;
        }
        /* equal scores: repair_play adds a random 0..3 to each and keeps the first on a tie */
        mv[0] = (M11Move){ks[0], 0, 0, 10.0 / 16};
        mv[1] = (M11Move){ks[1], 0, 0, 6.0 / 16};
        return 2;
    }
    int z = 0;
    while (z + 1 < n && !s->brk[z + 1]) z++;
    for (int kk = z + 1; kk <= n; kk++) {
        if (kk < n && !s->brk[kk]) continue;
        flip(s, kk);
        int ks2[2], c2 = merges(s, ks2);
        for (int j = 0; j < c2; j++) {
            int e2 = edge_of(s->p[0], s->p[ks2[j]], n), gl2 = gap_len(s, e2);
            if (gl2 <= 2 || (gl2 < n && !(gl2 & 1) && dgpot(s, e2) == 0)) mv[m++] = (M11Move){kk, ks2[j], 0, 0};
        }
        flip(s, kk);
    }
    if (!m) {
        if (!m11_all_restarts) for (int kk = z + 1; kk <= n; kk++) {
            if (kk < n && !s->brk[kk]) continue;
            flip(s, kk);
            int ks2[2];
            if (merges(s, ks2)) mv[m++] = (M11Move){kk, 0, 1, 0};
            flip(s, kk);
        }
        if (!m) for (int kk = z + 1; kk <= n; kk++) if (kk == n || s->brk[kk]) mv[m++] = (M11Move){kk, 0, 1, 0};
    }
    for (int j = 0; j < m; j++) mv[j].pr = 1.0 / m;
    return m;
}
/* play one move; *dh = 1 for a restart (a fully hostile position), *dn = 1 for a natural
 * presentation after its glue, *df the flips */
/* step value of the glue at cut k of s, as counted by repair_play (section 7) */
static int m11_glue_value(const St *s, int k) {
    int n = s->n, e = edge_of(s->p[0], s->p[k], n), gl = gap_len(s, e);
    return gl <= 2 ? 1 : (gl >= n ? 1 : 1 + dgpot(s, e));
}
static long m11_steps = 0;              /* running total of step values, kept by m11_apply */
static void m11_apply(St *s, const M11Move *mv, int *dh, int *dn, int *df) {
    if (mv->restart || mv->k2) m11_steps--;
    else m11_steps += m11_glue_value(s, mv->k1);
    flip(s, mv->k1);
    *df = 1; *dh = mv->restart; *dn = 0;
    if (mv->k2) { m11_steps += m11_glue_value(s, mv->k2); flip(s, mv->k2); (*df)++; }
    if (!mv->restart) *dn = junction_presentation(s) == 1;
}
static uint64_t m11_rs = 1;
static double m11_u(void) {
    m11_rs ^= m11_rs << 13; m11_rs ^= m11_rs >> 7; m11_rs ^= m11_rs << 17;
    return (m11_rs >> 11) * (1.0 / 9007199254740992.0);
}
static int m11_pick(const M11Move *mv, int m) {
    double u = m11_u(), acc = 0;
    for (int j = 0; j < m - 1; j++) { acc += mv[j].pr; if (u < acc) return j; }
    return m - 1;
}
/* continue the play of mode 11 from s for at most maxmoves moves, adding to the counts */
static void m11_rollout(St *s, int maxmoves, long *h, long *nn, long *f) {
    static M11Move mv[2 * MAXN + 4];
    for (int t = 0; s->r > 1 && t < maxmoves; t++) {
        int m = m11_moves(s, mv), j = m11_pick(mv, m), dh, dn, df;
        m11_apply(s, &mv[j], &dh, &dn, &df);
        *h += dh; *nn += dn; *f += df;
    }
}
/* the same, also counting the fresh fully hostile positions (the stuck position before them, if
 * any, had a free repair); *prev: kind of the last stuck position, 0 none, 1 free repair, 2 hostile */
static void m11_rollout_fresh(St *s, int maxmoves, int *prev, long *h, long *hf, long *nn) {
    static M11Move mv[2 * MAXN + 4];
    for (int t = 0; s->r > 1 && t < maxmoves; t++) {
        int m = m11_moves(s, mv), j = m11_pick(mv, m), dh, dn, df;
        if (mv[0].restart) { (*h)++; *hf += *prev != 2; *prev = 2; }
        else if (mv[0].k2) *prev = 1;
        m11_apply(s, &mv[j], &dh, &dn, &df);
        *nn += dn;
    }
}
/* m11_fresh_adv: the adversary of m11_adversary plays for fresh fully hostile positions only */
static int m11_fresh_adv = 0;
/* m11_obj_steps: the adversary plays for the potential loss (minus the total of step values) */
static int m11_obj_steps = 0;
/* m11_det_rule >= 0: no coins at all, always the first (0), last (1) or middle (2) listed move */
static int m11_det_rule = -1;
static long m11_fresh_count = 0;
/* the adversary: at every choice it takes the move with the largest total of
 * (fully hostile positions - lambda * natural presentations) over M random continuations of D moves */
/* chance under mode 11's coins that, from s (not stuck, or stuck), the next stuck position is
 * fully hostile; 0 if the stack is sorted first. Follows glue ties both ways with their weights. */
static double m11_next_fh(St *s, int depth) {
    static M11Move mvs[64][2 * MAXN + 4];
    if (s->r <= 1 || depth >= 63) return 0;
    M11Move *mv = mvs[depth];
    int m = m11_moves(s, mv);
    if (mv[0].restart) return 1;
    if (mv[0].k2) return 0;                         /* stuck with a free repair */
    double p = 0;
    for (int j = 0; j < m; j++) {
        flip(s, mv[j].k1);
        p += mv[j].pr * m11_next_fh(s, depth + 1);
        flip(s, mv[j].k1);
    }
    return p;
}
static long m11_q_hist[11], m11_q_n;
static double m11_q_sum, m11_q_max;
/* at a fully hostile s: mean over the restart options of m11_next_fh after the lift */
static double m11_restart_chain(St *s, const M11Move *mv, int m) {
    double q = 0;
    for (int j = 0; j < m; j++) { flip(s, mv[j].k1); q += m11_next_fh(s, 0); flip(s, mv[j].k1); }
    q /= m;
    m11_q_hist[(int)(q * 10)]++; m11_q_n++; m11_q_sum += q; if (q > m11_q_max) m11_q_max = q;
    return q;
}
static long m11_qf_hist[11], m11_qf_n;
static double m11_qf_sum, m11_qf_max;
/* at a stuck s with free repairs: mean over them of m11_next_fh after the repair's two flips */
static double m11_free_chain(St *s, const M11Move *mv, int m) {
    double q = 0;
    for (int j = 0; j < m; j++) {
        flip(s, mv[j].k1); flip(s, mv[j].k2);
        q += m11_next_fh(s, 0);
        flip(s, mv[j].k2); flip(s, mv[j].k1);
    }
    q /= m;
    m11_qf_hist[(int)(q * 10)]++; m11_qf_n++; m11_qf_sum += q; if (q > m11_qf_max) m11_qf_max = q;
    return q;
}
/* Section 22: expected length of the chain of glues that follows a move at a stuck position,
 * until the next stuck position or one run (glue ties weighted as mode 11 weighs them) */
static double m11_chain_from(St *s, int depth) {
    static M11Move mvs[64][2 * MAXN + 4];
    if (s->r <= 1 || depth >= 63) return 0;
    M11Move *mv = mvs[depth];
    int m = m11_moves(s, mv);
    if (mv[0].restart || mv[0].k2) return 0;           /* stuck */
    double e = 0;
    for (int j = 0; j < m; j++) {
        flip(s, mv[j].k1);
        e += mv[j].pr * (1 + m11_chain_from(s, depth + 1));
        flip(s, mv[j].k1);
    }
    return e;
}
/* at a stuck s: the mean over uniform restarts (lifts followed by a glue: the restart player, mode 13)
 * of the expected chain length; *frep: the same over mode 11's free repairs (their glue counts), or -1 */
static double m13_restart_chain_len(St *s, double *frep) {
    static M11Move mv[2 * MAXN + 4];
    int n = s->n, z = 0, m = 0;
    double e = 0;
    while (z + 1 < n && !s->brk[z + 1]) z++;
    for (int kk = z + 1; kk <= n; kk++) {
        if (kk < n && !s->brk[kk]) continue;
        flip(s, kk);
        int ks[2];
        if (merges(s, ks)) { e += m11_chain_from(s, 0); m++; }
        flip(s, kk);
    }
    if (frep) {
        int mm = m11_moves(s, mv);
        *frep = -1;
        if (!mv[0].restart) {
            double f = 0;
            for (int j = 0; j < mm; j++) {
                flip(s, mv[j].k1); flip(s, mv[j].k2);
                f += mv[j].pr * (1 + m11_chain_from(s, 0));
                flip(s, mv[j].k2); flip(s, mv[j].k1);
            }
            *frep = f;
        }
    }
    return m ? e / m : 0;
}
/* expected total of step values of the chain of glues from s until the next stuck position */
static double m11_chainval_from(St *s, int depth) {
    static M11Move mvs[64][2 * MAXN + 4];
    if (s->r <= 1 || depth >= 63) return 0;
    M11Move *mv = mvs[depth];
    int m = m11_moves(s, mv);
    if (mv[0].restart || mv[0].k2) return 0;
    double e = 0;
    for (int j = 0; j < m; j++) {
        int v = m11_glue_value(s, mv[j].k1);
        flip(s, mv[j].k1);
        e += mv[j].pr * (v + m11_chainval_from(s, depth + 1));
        flip(s, mv[j].k1);
    }
    return e;
}
/* at a stuck s: expected value of (wasted flip -1) + the chain after it, for a uniform restart
 * (mode 13), and in *v11 for mode 11's move */
static double m13_restart_chain_val(St *s, double *v11) {
    static M11Move mv[2 * MAXN + 4];
    int n = s->n, z = 0, m = 0;
    double e = 0;
    while (z + 1 < n && !s->brk[z + 1]) z++;
    for (int kk = z + 1; kk <= n; kk++) {
        if (kk < n && !s->brk[kk]) continue;
        flip(s, kk);
        int ks[2];
        if (merges(s, ks)) { e += -1 + m11_chainval_from(s, 0); m++; }
        flip(s, kk);
    }
    e = m ? e / m : 0;
    if (v11) {
        int mm = m11_moves(s, mv);
        if (mv[0].restart) *v11 = e;
        else {
            double f = 0;
            for (int j = 0; j < mm; j++) {
                flip(s, mv[j].k1);
                int v = m11_glue_value(s, mv[j].k2);
                flip(s, mv[j].k2);
                f += mv[j].pr * (-1 + v + m11_chainval_from(s, 0));
                flip(s, mv[j].k2); flip(s, mv[j].k1);
            }
            *v11 = f;
        }
    }
    return e;
}
/* Section 23: weighted chains. A glue worth +1, 0 or -1 earns cred_a, cred_b or cred_d credits;
 * the expected credits of the chain from s until the next stuck position */
static double cred_a = 1.0, cred_b = 3.0 / 11, cred_d = -5.0 / 11;
static double m11_chaincred_from(St *s, int depth) {
    static M11Move mvs[64][2 * MAXN + 4];
    if (s->r <= 1 || depth >= 63) return 0;
    M11Move *mv = mvs[depth];
    int m = m11_moves(s, mv);
    if (mv[0].restart || mv[0].k2) return 0;
    double e = 0;
    for (int j = 0; j < m; j++) {
        int v = m11_glue_value(s, mv[j].k1);
        flip(s, mv[j].k1);
        e += mv[j].pr * ((v > 0 ? cred_a : (v == 0 ? cred_b : cred_d)) + m11_chaincred_from(s, depth + 1));
        flip(s, mv[j].k1);
    }
    return e;
}
/* at a stuck s: expected credits after a uniform restart (mode 13); in *c11 after mode 11's move
 * (a free repair's glue counts, or a restart at a fully hostile position); *fh = 1 if fully hostile */
static double m13_restart_cred(St *s, double *c11, int *fh) {
    static M11Move mv[2 * MAXN + 4];
    int n = s->n, z = 0, m = 0;
    double e = 0;
    while (z + 1 < n && !s->brk[z + 1]) z++;
    for (int kk = z + 1; kk <= n; kk++) {
        if (kk < n && !s->brk[kk]) continue;
        flip(s, kk);
        int ks[2];
        if (merges(s, ks)) { e += m11_chaincred_from(s, 0); m++; }
        flip(s, kk);
    }
    e = m ? e / m : 0;
    int mm = m11_moves(s, mv);
    if (fh) *fh = mv[0].restart;
    if (c11) {
        if (mv[0].restart) *c11 = e;
        else {
            double f = 0;
            for (int j = 0; j < mm; j++) {
                flip(s, mv[j].k1);
                int v = m11_glue_value(s, mv[j].k2);
                flip(s, mv[j].k2);
                f += mv[j].pr * ((v > 0 ? cred_a : (v == 0 ? cred_b : cred_d)) + m11_chaincred_from(s, 0));
                flip(s, mv[j].k2); flip(s, mv[j].k1);
            }
            *c11 = f;
        }
    }
    return e;
}
/* Section 23: glue types. 0 junction (gap of length 1), 1 split of a gap of length >= 3 into two odd
 * pieces or of an even gap (worth 0), 2 end glue of an even gap (worth +1, including length 2),
 * 3 end glue of an odd gap of length >= 3 (worth 0), 4 split of an odd gap into two even pieces
 * (worth -1). Over a play, (junctions - splits of either kind) and (even ends - odd ends - 2 x the
 * last kind) change only by the initial numbers of gaps and of even gaps. */
static int glue_type(const St *s, int k) {
    int n = s->n, e = edge_of(s->p[0], s->p[k], n), l = 0, r = 0;
    for (int j = 1; j < n && !edge_glued(s, ((e - j) % n + n) % n); j++) l++;
    for (int j = 1; j < n && l + r + 1 < n && !edge_glued(s, (e + j) % n); j++) r++;
    int L = l + r + 1;
    if (L >= n || L == 1) return 0;
    if (l == 0 || r == 0) return (L & 1) ? 3 : 2;
    if (!(L & 1)) return 1;
    return (l & 1) ? 1 : 4;
}
static void m11_chaintypes_from(St *s, int depth, double w, double *cnt) {
    static M11Move mvs[64][2 * MAXN + 4];
    if (s->r <= 1 || depth >= 63) return;
    M11Move *mv = mvs[depth];
    int m = m11_moves(s, mv);
    if (mv[0].restart || mv[0].k2) return;
    for (int j = 0; j < m; j++) {
        cnt[glue_type(s, mv[j].k1)] += w * mv[j].pr;
        flip(s, mv[j].k1);
        m11_chaintypes_from(s, depth + 1, w * mv[j].pr, cnt);
        flip(s, mv[j].k1);
    }
}
/* at a stuck s: expected numbers of each glue type in the chain after mode 11's move (a free repair's
 * glue included); returns 1 if s is fully hostile. With all = 1, after mode 13's uniform restart. */
static int m11_move_types(St *s, double *cnt, int all) {
    static M11Move mv[2 * MAXN + 4];
    int n = s->n, z = 0, m = 0, mm = m11_moves(s, mv);
    for (int t = 0; t < 5; t++) cnt[t] = 0;
    if (mv[0].restart || all) {
        while (z + 1 < n && !s->brk[z + 1]) z++;
        for (int kk = z + 1; kk <= n; kk++) if (kk == n || s->brk[kk]) {
            flip(s, kk);
            int ks[2];
            if (merges(s, ks)) m++;
            flip(s, kk);
        }
        for (int kk = z + 1; kk <= n; kk++) if (kk == n || s->brk[kk]) {
            flip(s, kk);
            int ks[2];
            if (merges(s, ks)) m11_chaintypes_from(s, 0, 1.0 / m, cnt);
            flip(s, kk);
        }
        return mv[0].restart;
    }
    for (int j = 0; j < mm; j++) {
        flip(s, mv[j].k1);
        cnt[glue_type(s, mv[j].k2)] += mv[j].pr;
        flip(s, mv[j].k2);
        m11_chaintypes_from(s, 0, mv[j].pr, cnt);
        flip(s, mv[j].k2); flip(s, mv[j].k1);
    }
    return 0;
}
static double type_al = 7.0 / 11, type_be = 4.0 / 11, type_ga = 0;
static double type_credit(const double *c) {
    return type_al * (c[0] + c[1] + c[2] + c[3] + c[4]) + type_be * (c[0] - c[1] - c[4]) + type_ga * (c[2] - c[3] - 2 * c[4]);
}
/* objective of "hardlen": chain length (default), chain value (HARDVAL), or the credits of mode 11's
 * move at a fully hostile position (HARDCRED; 1e9 at other stuck positions) */
static double hardlen_obj(St *s) {
    if (getenv("HARDTYPE")) { double c[5]; m11_move_types(s, c, 0); return type_credit(c); }
    if (getenv("HARDCRED")) { double c; int fh; m13_restart_cred(s, &c, &fh); return fh ? c : 1e9; }
    return getenv("HARDVAL") ? m13_restart_chain_val(s, NULL) : m13_restart_chain_len(s, NULL);
}
/* section 24: the junction edge (lower value of the edge) stalled at a stuck s with a long top, or -1 */
static int stalled_junction(const St *s) {
    int n = s->n;
    if (n < 2 || s->brk[1]) return -1;
    int x = s->p[0], w = (x + 1) % n;
    if (s->pos[w] == 1) w = (x + n - 1) % n;
    return edge_of(x, w, n);
}
/* from s, play mode 11 with its coins until edge e is glued (or one run); number of stalls at e */
static int junction_stalls_rollout(St *s, int e) {
    static M11Move mv[2 * MAXN + 4];
    int st = 0;
    for (int t = 0; s->r > 1 && !edge_glued(s, e) && t < 4 * s->n; t++) {
        int m = m11_moves(s, mv);
        if ((mv[0].restart || mv[0].k2) && stalled_junction(s) == e) st++;
        int j = m11_pick(mv, m), dh, dn, df;
        m11_apply(s, &mv[j], &dh, &dn, &df);
    }
    return st;
}
/* section 28: from a fully hostile s, the chance that mode 11's play from there (restart included) meets
 * no further fully hostile position before the stack is one run, over K continuations */
static double m11_escape(const St *s0, int K) {
    static St c;
    static M11Move mv[2 * MAXN + 4];
    int esc = 0;
    for (int k = 0; k < K; k++) {
        c = *s0;
        int m = m11_moves(&c, mv), j = m11_pick(mv, m), dh, dn, df, again = 0;
        m11_apply(&c, &mv[j], &dh, &dn, &df);                 /* the restart */
        for (int t = 0; c.r > 1 && t < 4 * c.n && !again; t++) {
            m = m11_moves(&c, mv);
            if (mv[0].restart) again = 1;
            j = m11_pick(mv, m);
            m11_apply(&c, &mv[j], &dh, &dn, &df);
        }
        esc += !again;
    }
    return (double)esc / K;
}
/* section 24: in m11_adversary, stuck positions with a long top (each stalls one junction) [0], with a
 * single top [1], junction glues [2] and all glues [3] */
static long m11_jstat[8];   /* [4] glues joining two single values, [5] those right after a restart, [6] restarts, [7] odd end glues */
static int glue_type(const St *s, int k);
static int m11_after_restart = 0;
static long m11_tenths[10];   /* section 27: stuck positions by tenth of the glues done */
/* m11_gap_hist[1][g]: fully hostile positions g glues after the previous one ([0]: the first) */
static long m11_gap_hist[2][64];
/* which choices the adversary makes (ADVMASK): 1 glue ties, 2 free repairs, 4 restarts */
static int m11_adv_mask = 7;
/* m11_appr[p][j]: fully hostile positions whose previous stuck position was p (0 none, 1 with a free
 * repair, 2 hostile) with j natural presentations since it (3: three or more) */
static long m11_appr[3][4];
static void m11_adversary(const int *P, int n, double lambda, int M, int D, uint64_t seed, long *H, long *N, long *F) {
    static St s, c;
    static M11Move mv[2 * MAXN + 4];
    init_state(&s, P, n);
    m11_rs = 0x9E3779B97F4A7C15ULL * (seed + 1);
    *H = *N = *F = 0;
    m11_steps = 0;
    m11_after_restart = 0;
    long r0m1 = s.r - 1;
    int since = -1;                      /* glues since the last fully hostile position */
    int prev = 0, nsince = 0;            /* previous stuck position: 0 none, 1 free repair, 2 hostile; N since */
    while (s.r > 1 && *F < 4 * n) {
        int m = m11_moves(&s, mv), best = 0, dh, dn, df;
        int kind = mv[0].restart ? 4 : (mv[0].k2 ? 2 : 1);   /* restart, free repair, glue */
        if (mv[0].restart || mv[0].k2) {               /* a stuck position: long top or single */
            if (s.n > 1 && !s.brk[1]) m11_jstat[0]++; else m11_jstat[1]++;
            int tenth = r0m1 > 0 ? (int)(10 * (long)m11_jstat[3] / r0m1) : 0;
            m11_tenths[tenth > 9 ? 9 : tenth]++;
        }
        if (m11_det_rule >= 0) best = m11_det_rule == 0 ? 0 : (m11_det_rule == 1 ? m - 1 : m / 2);
        else if (M == 0 || !(m11_adv_mask & kind)) best = m11_pick(mv, m);
        else if (m > 1) {
            double bv = -1e18;
            for (int j = 0; j < m; j++) {
                double tot = 0;
                for (int r = 0; r < M; r++) {
                    long h = 0, nn = 0, f = 0, hf = 0;
                    c = s;
                    if (m11_fresh_adv) {
                        long sv = m11_steps;
                        int pv = prev;
                        if (mv[0].restart) { h++; hf += pv != 2; pv = 2; }
                        else if (mv[0].k2) pv = 1;
                        m11_apply(&c, &mv[j], &dh, &dn, &df);
                        nn += dn;
                        m11_rollout_fresh(&c, D, &pv, &h, &hf, &nn);
                        m11_steps = sv;
                        tot += hf - lambda * nn;
                        continue;
                    }
                    long st0 = m11_steps;
                    m11_apply(&c, &mv[j], &dh, &dn, &df);
                    h += dh; nn += dn;
                    m11_rollout(&c, D, &h, &nn, &f);
                    tot += m11_obj_steps ? (double)(st0 - m11_steps) : h - lambda * nn;
                    m11_steps = st0;
                }
                if (tot > bv) { bv = tot; best = j; }
            }
        }
        if (mv[0].restart && getenv("CHAINQ")) m11_restart_chain(&s, mv, m);
        if (!mv[0].restart && mv[0].k2 && getenv("CHAINQ")) m11_free_chain(&s, mv, m);
        {   /* the glue of this move (its second cut for a free repair) */
            int kg = mv[best].k2 ? mv[best].k2 : (mv[best].restart ? 0 : mv[best].k1);
            if (kg) {
                if (mv[best].k2) flip(&s, mv[best].k1);
                int gt = glue_type(&s, kg);
                if (mv[best].k2) flip(&s, mv[best].k1);
                m11_jstat[2] += gt == 0;
                m11_jstat[3]++;
                m11_jstat[7] += gt == 3;                     /* end glue of an odd gap */
                if (gt == 1 || gt == 4) {                    /* a split: it joins two single values */
                    m11_jstat[4]++;
                    if (m11_after_restart) m11_jstat[5]++;
                }
            }
            if (mv[best].restart) m11_jstat[6]++;
            m11_after_restart = mv[best].restart;
        }
        m11_apply(&s, &mv[best], &dh, &dn, &df);
        *H += dh; *N += dn; *F += df;
        if (dh) { m11_gap_hist[since < 0 ? 0 : 1][since > 63 ? 63 : (since < 0 ? 0 : since)]++; since = 0; }
        else if (since >= 0) since++;
        if (mv[0].restart || mv[0].k2) {
            if (mv[0].restart) { m11_appr[prev][nsince > 3 ? 3 : nsince]++; m11_fresh_count += prev != 2; }
            prev = mv[0].restart ? 2 : 1; nsince = 0;
        }
        nsince += dn;
    }
}

static int hunter_nu2(const int *P, int n) {    /* 2 nu under the matching (2i, 2i+1) */
    static int run[MAXN];
    int nr = 0;
    run[0] = 0;
    for (int i = 1; i < n; i++) { if (!tadj(P[i - 1], P[i], n)) nr++; run[i] = nr; }
    static int rpos[MAXN];
    for (int i = 0; i < n; i++) rpos[P[i]] = i;
    int S = 0, B = 0;
    static int hasblock[MAXN];
    for (int i = 0; i <= nr; i++) hasblock[i] = 0;
    for (int i = 0; i < n; i++) {
        int v = P[i], w = v ^ 1;
        if (run[rpos[w]] != run[i]) S++;
        else hasblock[run[i]] = 1;
    }
    /* Hunter's blocks: within a run, the values whose partners are in the run form one block */
    for (int i = 0; i <= nr; i++) B += hasblock[i];
    return 3 * S + 4 * B;
}
static int hunter_B(const int *P, int n) {
    int nu2 = hunter_nu2(P, n), S = 0;
    static int run[MAXN], rpos[MAXN];
    int nr = 0;
    run[0] = 0;
    for (int i = 1; i < n; i++) { if (!tadj(P[i - 1], P[i], n)) nr++; run[i] = nr; }
    for (int i = 0; i < n; i++) rpos[P[i]] = i;
    for (int i = 0; i < n; i++) if (run[rpos[P[i] ^ 1]] != run[i]) S++;
    return (nu2 - 3 * S) / 4;
}


/* returns 2 * (min_t (t + 2 r_t)) and records the argmin and the cuts */
static int g_arg_t, g_arg_r;
static int play2(const char *who, const int *P, int n, Tape *tape) {
    static St s;
    init_state(&s, P, n);
    int oh = look_H;
    int ok_ = group_k, oo_ = group_off;
    group_k = 0; group_off = 0;
    if (!strncmp(who, "lookH", 5)) look_H = atoi(who + 5);
    else if (!strcmp(who, "greedy")) look_H = 0;
    else if (!strncmp(who, "rgr_", 4) || !strncmp(who, "rgt_", 4) || !strncmp(who, "rgs_", 4)) {
        /* randomized player (rgt: avoiding traps; rgs: also preferring lone exposures), seed S */
        look_H = 0; rand_mode = 1; trap_avoid = who[2] != 'r'; single_pref = who[2] == 's';
        rgs = 0x9E3779B97F4A7C15ULL * ((uint64_t)atol(who + 4) + 1);
        for (int i = 0; i < 8; i++) rgnext();
    }
    else if (!strncmp(who, "group", 5)) {      /* groupK_O */
        look_H = 0;
        group_k = atoi(who + 5);
        const char *u = strchr(who, '_');
        group_off = u ? atoi(u + 1) : 0;
    }
    else { fprintf(stderr, "unknown player %s\n", who); exit(2); }
    int best = 2 * s.r, t = 0;
    g_arg_t = 0; g_arg_r = s.r;
    if (tape) tape->len = 0;
    while (s.r > 1 && t < 4 * n) {
        int k = choose(&s);
        if (tape) tape->cut[tape->len++] = k;
        flip(&s, k);
        t++;
        if (t + 2 * s.r < best) { best = t + 2 * s.r; g_arg_t = t; g_arg_r = s.r; }
    }
    look_H = oh;
    group_k = ok_; group_off = oo_;
    rand_mode = 0; trap_avoid = 0; single_pref = 0;
    return 2 * best;
}
/* score in flips, rounded up: min_t (t + 2 r_t) - nu_0; bestgroupK: the best offset */
static int play(const char *who, const int *P, int n) {
    if (!strncmp(who, "rgavg", 5) || !strncmp(who, "rgtavg", 6) || !strncmp(who, "rgsavg", 6)) {   /* mean of rgr_/rgt_/rgs_ 1..K */
        char t = who[2] == 'a' ? 'r' : who[2];
        int K = atoi(who + (t == 'r' ? 5 : 6));
        long sum = 0;
        char buf[32];
        for (int k = 1; k <= K; k++) { snprintf(buf, sizeof buf, "rg%c_%d", t, k); sum += play2(buf, P, n, NULL); }
        long x = sum - (long)K * hunter_nu2(P, n);        /* in half flips, summed over seeds */
        long d = 2L * K;
        return (int)(x >= 0 ? (x + d - 1) / d : -((-x) / d));
    }
    if (!strncmp(who, "rdb", 3)) {
        /* rdbS: the reset player over seeds 1..S: 10000 * (times the outstanding debt reached 2)
         * + 100 * (largest debt) + mean resets (+ B0) */
        int S = atoi(who + 3); if (S < 1) S = 4;
        double tot = 0; int worst = 0; long two = 0, res = 0;
        for (int k = 1; k <= S; k++) {
            long ph; res += reset_play(P, n, (uint64_t)k, NULL, &ph, NULL);
            int run = 0;
            for (int i = 0; i < g_nev; i++) {
                char c = g_ev[i];
                if (c == 'R' || c == 'L' || c == '-') { run++; if (run > worst) worst = run; if (run >= 2) two++; }
                else if (c == 'N') run = run > 0 ? run - 1 : 0;
            }
        }
        tot = 10000.0 * two + 100.0 * worst + (double)res / S;
        return (int)lround(tot) + hunter_B(P, n);
    }
    if (!strncmp(who, "rsl", 3)) {
        /* rslS: the reset player over seeds 1..S: 100 * mean potential loss (minus the total of
         * step values; positive means more than 2 (r_0 - 1) - Phi_start flips) (+ B0) */
        int S = atoi(who + 3); if (S < 1) S = 4;
        double tot = 0;
        for (int k = 1; k <= S; k++) { long ph; reset_play(P, n, (uint64_t)k, NULL, &ph, NULL); tot -= ph; }
        return (int)lround(100.0 * tot / S) + hunter_B(P, n);
    }
    if (!strncmp(who, "rst", 3)) {
        /* rstS: the reset player over seeds 1..S: 100 * mean resets (+ B0) */
        int S = atoi(who + 3); if (S < 1) S = 4;
        double tot = 0;
        for (int k = 1; k <= S; k++) tot += reset_play(P, n, (uint64_t)k, NULL, NULL, NULL);
        return (int)lround(100.0 * tot / S) + hunter_B(P, n);
    }
    if (!strncmp(who, "ksb", 3)) {
        /* ksbD_S: K-safe player (K = 8, repairs of at most D flips), seeds 1..S:
         * 100000 * positions not 8-safe + 1000 * losses + 10 * K-safe blocks (+ B0) */
        int dmax = atoi(who + 3);
        const char *u = strchr(who, '_');
        int S = u ? atoi(u + 1) : 4;
        double tot = 0;
        for (int k = 1; k <= S; k++) {
            KSStat q; ks_play(P, n, (uint64_t)k, dmax, 8, &q, NULL);
            tot += 100000.0 * q.unsafe + 1000.0 * q.loss + 10.0 * q.kblocks;
        }
        return (int)lround(tot / S) + hunter_B(P, n);
    }
    if (!strncmp(who, "nlb", 3)) {
        /* nlbD_K: never-losing player with repairs of at most D flips, seeds 1..K:
         * 1000 * mean losses + 10 * mean number of repairs longer than 2 flips (+ B0) */
        int dmax = atoi(who + 3);
        const char *u = strchr(who, '_');
        int K = u ? atoi(u + 1) : 4;
        double tot = 0;
        for (int k = 1; k <= K; k++) {
            NLStat q; nl_play(P, n, (uint64_t)k, dmax, &q, NULL, NULL);
            tot += 1000.0 * q.loss + 10.0 * q.long_rep;
        }
        return (int)lround(tot / K) + hunter_B(P, n);
    }
    if (!strncmp(who, "rpb", 3)) {
        int mode = atoi(who + 3);
        const char *u = strchr(who, '_');
        int K = u ? atoi(u + 1) : 8;
        static St st0;
        init_state(&st0, P, n);
        double tot = 0;
        for (int k = 1; k <= K; k++) {
            RepStat rs_;
            repair_play(P, n, (uint64_t)k, mode, &rs_, NULL);
            tot += 2.0 * (st0.r - 1) - rs_.good + rs_.lgv_good;
        }
        return (int)lround(100 * (tot / K - 18.0 * n / 11)) + hunter_B(P, n);
    }
    if (!strncmp(who, "invcoin", 7)) {
        /* invcoinM_K (section 14): sorting the inverse stack and reversing the word sorts the
         * stack, so a player may use whichever of the two is better. Returns
         * 100 * min over {stack, inverse} of (mean coin loss over seeds 1..K - allowance), where
         * the coin loss is stalled - natural + glues worth -1 (+ unpaid stuck single values) and
         * the allowance is 18 n / 11 - (2 (r_0 - 1) - Phi_start) (+ B0). Positive: both break. */
        int mode = atoi(who + 7);
        const char *u = strchr(who, '_');
        int K = u ? atoi(u + 1) : 4;
        static int Qi[MAXN];
        double best = 1e18;
        for (int side = 0; side < 2; side++) {
            const int *A = P;
            if (side) { for (int i = 0; i < n; i++) Qi[P[i]] = i; A = Qi; }
            double tot = 0;
            for (int k = 1; k <= K; k++) {
                RepStat q; repair_play(A, n, (uint64_t)k, mode, &q, NULL);
                tot += (double)q.pst - q.pnat + q.badsplit + q.lone_stall;
            }
            double margin = tot / K - (18.0 * n / 11 - start_cost(A, n));
            if (margin < best) best = margin;
        }
        return (int)lround(100 * best) + hunter_B(P, n);
    }
    if (!strncmp(who, "chainq", 6)) {
        /* chainq_K (section 21): mode 11's own coins, seeds 1..K: 100 * the largest chance, over the
         * fully hostile positions met, that a uniform restart's next stuck position is fully hostile */
        const char *u = strchr(who, '_');
        int K = u ? atoi(u + 1) : 4;
        m11_q_max = 0;
        setenv("CHAINQ", "1", 1);
        for (int k = 1; k <= K; k++) { long H, N, F; m11_adversary(P, n, 0, 0, 0, (uint64_t)k, &H, &N, &F); }
        return (int)lround(100 * m11_q_max) + hunter_B(P, n);
    }
    if (!strncmp(who, "advfr", 5)) {
        /* advfr_K (section 21): the adversary picks all of mode 11's coins and plays for fresh fully
         * hostile positions (the stuck position before them had a free repair, or there was none);
         * objective 100 * mean number of them over seeds 1..K (+ B0) */
        const char *u = strchr(who, '_');
        int K = u ? atoi(u + 1) : 2;
        m11_fresh_adv = 1; m11_fresh_count = 0;
        for (int k = 1; k <= K; k++) { long H, N, F; m11_adversary(P, n, 0.0, 8, 40, (uint64_t)k, &H, &N, &F); }
        m11_fresh_adv = 0;
        return (int)lround(100.0 * m11_fresh_count / K) + hunter_B(P, n);
    }
    if (!strncmp(who, "rloss", 5)) {
        /* rlossM_K (section 21): repair mode M over seeds 1..K: 100 * (mean potential loss, minus
         * the total of step values, - allowance) (+ B0) */
        int mode = atoi(who + 5);
        const char *u = strchr(who, '_');
        int K = u ? atoi(u + 1) : 1;
        double tot = 0;
        for (int k = 1; k <= K; k++) { RepStat q; repair_play(P, n, (uint64_t)k, mode, &q, NULL); tot -= q.sum; }
        return (int)lround(100 * (tot / K - (18.0 * n / 11 - start_cost(P, n)))) + hunter_B(P, n);
    }
    if (!strncmp(who, "detbd", 5)) {
        /* detbdR (section 21): mode 11 with the fixed rule R instead of coins: 100 * (H - N - allowance),
         * the Theorem C'' bound without B (+ B0) */
        long H, N, F;
        m11_det_rule = atoi(who + 5);
        m11_adversary(P, n, 0.0, 0, 0, 1, &H, &N, &F);
        m11_det_rule = -1;
        return (int)lround(100 * ((double)H - N - (18.0 * n / 11 - start_cost(P, n)))) + hunter_B(P, n);
    }
    if (!strncmp(who, "detls", 5)) {
        /* detlsR (section 21): mode 11 with its coins replaced by a fixed rule R (0 first, 1 last,
         * 2 middle listed move): 100 * (potential loss - allowance) (+ B0) */
        long H, N, F;
        m11_det_rule = atoi(who + 5);
        m11_adversary(P, n, 0.0, 0, 0, 1, &H, &N, &F);
        m11_det_rule = -1;
        return (int)lround(100 * (-m11_steps - (18.0 * n / 11 - start_cost(P, n)))) + hunter_B(P, n);
    }
    if (!strncmp(who, "advlh", 5)) {
        /* advlh_K (section 21): as advls_K, but the adversary plays for fully hostile positions
         * (its rollouts score them), which loses more potential than playing for the loss itself */
        const char *u = strchr(who, '_');
        int K = u ? atoi(u + 1) : 2;
        double tot = 0;
        for (int k = 1; k <= K; k++) { long H, N, F; m11_adversary(P, n, 0.0, 8, 40, (uint64_t)k, &H, &N, &F); tot -= m11_steps; }
        return (int)lround(100 * (tot / K - (18.0 * n / 11 - start_cost(P, n)))) + hunter_B(P, n);
    }
    if (!strncmp(who, "advls", 5)) {
        /* advls_K (section 21): the adversary picks mode 11's coins to lose the most potential;
         * objective 100 * (mean potential loss - allowance) over seeds 1..K, where the potential
         * loss is minus the total of step values, so flips <= start_cost + loss + 6 (+ B0) */
        const char *u = strchr(who, '_');
        int K = u ? atoi(u + 1) : 2;
        double tot = 0;
        m11_obj_steps = 1;
        for (int k = 1; k <= K; k++) { long H, N, F; m11_adversary(P, n, 0.0, 8, 40, (uint64_t)k, &H, &N, &F); tot -= m11_steps; }
        m11_obj_steps = 0;
        return (int)lround(100 * (tot / K - (18.0 * n / 11 - start_cost(P, n)))) + hunter_B(P, n);
    }
    if (!strncmp(who, "advhn", 5)) {
        /* advhn_K (section 21): the adversary plays mode 11's coins against H - N; objective
         * 100 * mean (H - N) over seeds 1..K, without the allowance (+ B0) */
        const char *u = strchr(who, '_');
        int K = u ? atoi(u + 1) : 2;
        double tot = 0;
        for (int k = 1; k <= K; k++) { long H, N, F; m11_adversary(P, n, 1.0, 8, 40, (uint64_t)k, &H, &N, &F); tot += (double)H - N; }
        return (int)lround(100 * tot / K) + hunter_B(P, n);
    }
    if (!strncmp(who, "sigma", 5)) {
        /* sigma_K (section 27): mode 11's own coins, seeds 1..K: 1000 * the margin of section 25's
         * condition, sigma (4/11 + h) - (7/11 - lambda), with sigma = stalls / junctions, h = pair
         * formations right after restarts / n and lambda = single stuck tops / n (positive: it fails) */
        const char *u = strchr(who, '_');
        int K = u ? atoi(u + 1) : 4;
        long st = 0, si = 0, ju = 0, pr = 0;
        for (int k = 1; k <= K; k++) {
            long H, N, F;
            memset(m11_jstat, 0, sizeof m11_jstat);
            m11_adversary(P, n, 0.0, 0, 0, (uint64_t)k, &H, &N, &F);
            st += m11_jstat[0]; si += m11_jstat[1]; ju += m11_jstat[2]; pr += m11_jstat[5];
        }
        double sig = ju ? (double)st / ju : 0, h = (double)pr / K / n, lam = (double)si / K / n;
        return (int)lround(1000 * (sig * (4.0 / 11 + h) - (7.0 / 11 - lam))) + hunter_B(P, n);
    }
    if (!strncmp(who, "advfh", 5) || !strncmp(who, "advbd", 5)) {
        /* advfh_K / advbd_K (section 21): the adversary picks mode 11's coins (8 continuations of
         * 40 moves), seeds 1..K. advfh: 100 * mean fully hostile positions; advbd: the adversary
         * plays against H - N, objective 100 * (mean (H - N) - allowance) (+ B0) */
        int bd = !strncmp(who, "advbd", 5);
        const char *u = strchr(who, '_');
        int K = u ? atoi(u + 1) : 2;
        double tot = 0;
        for (int k = 1; k <= K; k++) {
            long H, N, F;
            m11_adversary(P, n, bd ? 1.0 : 0.0, 8, 40, (uint64_t)k, &H, &N, &F);
            tot += bd ? (double)H - N : (double)H;
        }
        double sc = tot / K;
        if (bd) sc -= 18.0 * n / 11 - start_cost(P, n);
        return (int)lround(100 * sc) + hunter_B(P, n);
    }
    if (!strncmp(who, "fhstall", 7)) {
        /* fhstallM_K (section 19): mode 11 or 12 over seeds 1..K: 100 * mean number of stuck
         * positions with no one-flip repair worth a point (where these modes restart) (+ B0) */
        int mode = atoi(who + 7);
        const char *u = strchr(who, '_');
        int K = u ? atoi(u + 1) : 8;
        double tot = 0;
        for (int k = 1; k <= K; k++) { RepStat q; repair_play(P, n, (uint64_t)k, mode, &q, NULL); tot += q.restarts; }
        return (int)lround(100 * tot / K) + hunter_B(P, n);
    }
    if (!strncmp(who, "anyrep", 6)) {
        /* anyrepM_K (section 19): any repair mode M: 100 * (mean over seeds 1..K of wasted flips
         * - wasted flips repaid by their next glue - natural presentations + glues worth -1,
         * minus the allowance) (+ B0) */
        int mode = atoi(who + 6);
        const char *u = strchr(who, '_');
        int K = u ? atoi(u + 1) : 8;
        double tot = 0;
        for (int k = 1; k <= K; k++) {
            RepStat q; repair_play(P, n, (uint64_t)k, mode, &q, NULL);
            tot += (double)q.waste - q.repaid_any - q.pnat + q.badsplit;
        }
        return (int)lround(100 * (tot / K - (18.0 * n / 11 - start_cost(P, n)))) + hunter_B(P, n);
    }
    if (!strncmp(who, "repaid", 6)) {
        /* repaidM_K (section 18): restart player mode M: 100 * (mean over seeds 1..K of
         * stalled + stuck single values - natural - restarts repaid by their next glue + glues
         * worth -1, minus the allowance 18 n / 11 - (2 (r_0 - 1) - Phi_start)) (+ B0) */
        int mode = atoi(who + 6);
        const char *u = strchr(who, '_');
        int K = u ? atoi(u + 1) : 8;
        double tot = 0;
        for (int k = 1; k <= K; k++) {
            RepStat q; repair_play(P, n, (uint64_t)k, mode, &q, NULL);
            tot += (double)q.pst + q.lone_stall - q.pnat - q.repay + q.badsplit;
        }
        return (int)lround(100 * (tot / K - (18.0 * n / 11 - start_cost(P, n)))) + hunter_B(P, n);
    }
    if (!strncmp(who, "coinmix", 7)) {
        /* coinmix_K: the player that picks one of modes 5, 7, 9, 13 at random at the start (a
         * hidden choice): 100 * mean over the four modes and seeds 1..K of (stalled - natural +
         * glues worth -1 + stuck single values left unpaid) (+ B0) */
        const char *u = strchr(who, '_');
        int K = u ? atoi(u + 1) : 4;
        static const int modes[4] = {5, 7, 9, 13};
        double tot = 0;
        for (int mi = 0; mi < 4; mi++)
            for (int k = 1; k <= K; k++) {
                RepStat q; repair_play(P, n, (uint64_t)k, modes[mi], &q, NULL);
                tot += (double)q.pst - q.pnat + q.badsplit + q.lone_stall;
            }
        return (int)lround(100 * tot / (4.0 * K)) + hunter_B(P, n);
    }
    if (!strncmp(who, "coin", 4)) {
        /* coinM_K: repair player mode M over seeds 1..K: 100 * mean (stalled - natural junction
         * presentations + glues worth -1). Section 10: the record follows if this stays below
         * (3/22 - eps) n. (+ B0) */
        int mode = atoi(who + 4);
        const char *u = strchr(who, '_');
        int K = u ? atoi(u + 1) : 8;
        double tot = 0;
        for (int k = 1; k <= K; k++) {
            RepStat q; repair_play(P, n, (uint64_t)k, mode, &q, NULL);
            tot += (double)q.pst - q.pnat + q.badsplit + q.lone_stall;
        }
        return (int)lround(100 * tot / K) + hunter_B(P, n);
    }
    if (!strncmp(who, "rpf", 3)) {     /* rpfM_K: the actual flips of the repair player, minus nu_0 */
        int mode = atoi(who + 3);
        const char *u = strchr(who, '_');
        int K = u ? atoi(u + 1) : 8;
        double tot = 0;
        for (int k = 1; k <= K; k++) {
            RepStat rs_;
            repair_play(P, n, (uint64_t)k, mode, &rs_, NULL);
            tot += rs_.t;
        }
        return (int)lround(tot / K) - (hunter_nu2(P, n) + 1) / 2;
    }
    if (!strncmp(who, "early", 5)) {
        /* earlyF_K: stop rgt_1..rgt_K after F% of the r_0 - 1 glues and return
         * 100 (mean of t + 2 r_t there - 18 n / 11) + B_0, so that grow reports the
         * record margin of that fixed stopping rule (positive: the rule fails) */
        int F = atoi(who + 5);
        const char *u = strchr(who, '_');
        int K = u ? atoi(u + 1) : 8;
        double tot = 0;
        static Tape tp;
        static St st;
        for (int k = 1; k <= K; k++) {
            char buf[32];
            snprintf(buf, sizeof buf, "rgt_%d", k);
            play2(buf, P, n, &tp);
            init_state(&st, P, n);
            int r0 = st.r, goal = (r0 - 1) * F / 100, t = 0;
            while (t < tp.len && r0 - st.r < goal) flip(&st, tp.cut[t++]);
            tot += t + 2 * st.r;
        }
        return (int)lround(100 * (tot / K - 18.0 * n / 11)) + hunter_B(P, n);
    }
    if (!strncmp(who, "bestgroup", 9)) {
        int k = atoi(who + 9), best = 1 << 30;
        char buf[32];
        for (int o = 0; o < k; o++) {
            snprintf(buf, sizeof buf, "group%d_%d", k, o);
            int v = play2(buf, P, n, NULL);
            if (v < best) best = v;
        }
        int x = best - hunter_nu2(P, n);
        return x >= 0 ? (x + 1) / 2 : -((-x) / 2);
    }
    int x = play2(who, P, n, NULL) - hunter_nu2(P, n);
    return x >= 0 ? (x + 1) / 2 : -((-x) / 2);
}

/* ---------------- adversaries (as in unit_game_campaign.c) ---------------- */
static uint64_t rs = 88172645463325252ULL;
static inline uint64_t rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static inline double urand(void) { return (rnd() >> 11) * (1.0 / 9007199254740992.0); }
static inline int irand(int m) { return (int)(rnd() % (uint64_t)m); }

static void print_stack(const int *P, int n) {
    printf("[");
    for (int i = 0; i < n; i++) printf(i ? ", %d" : "%d", P[i]);
    printf("]\n");
}

static void insert_pair(const int *S, int m, int i, int a, int b, int lowfirst, int *out) {
    int lo = lowfirst ? 2 * i : 2 * i + 1, hi = lowfirst ? 2 * i + 1 : 2 * i;
    int k = 0;
    for (int pos = 0; pos < m + 2; pos++) {
        if (pos == a) out[pos] = lo;
        else if (pos == b) out[pos] = hi;
        else { int v = S[k++]; out[pos] = v >= 2 * i ? v + 2 : v; }
    }
}

static void grow(const char *who, const int *start, int m, int target, int tries, int polish) {
    static int S[MAXN], T[MAXN], B[MAXN];
    memcpy(S, start, m * sizeof(int));
    int cs = play(who, S, m) - hunter_B(S, m);
    printf("n %d score-B0 %d per-pair %.4f\n", m, cs, 2.0 * cs / m);
    time_t t0 = time(NULL);
    while (m < target) {
        int best = -1000000;
        for (int t = 0; t < tries; t++) {
            int i = irand(m / 2 + 1);
            int a = irand(m + 2), b = irand(m + 1);
            if (b >= a) b++;
            if (a > b) { int x = a; a = b; b = x; }
            insert_pair(S, m, i, a, b, irand(2), T);
            int sc = play(who, T, m + 2) - hunter_B(T, m + 2);
            if (sc > best) { best = sc; memcpy(B, T, (m + 2) * sizeof(int)); }
        }
        m += 2;
        memcpy(S, B, m * sizeof(int));
        cs = best;
        for (int t = 0; t < polish; t++) {
            memcpy(T, S, m * sizeof(int));
            int i = irand(m), j = irand(m - 1);
            if (j >= i) j++;
            if (i > j) { int x = i; i = j; j = x; }
            if (urand() < 0.5) { int x = T[i]; T[i] = T[j]; T[j] = x; }
            else for (int u = i, v = j; u < v; u++, v--) { int x = T[u]; T[u] = T[v]; T[v] = x; }
            int sc = play(who, T, m) - hunter_B(T, m);
            if (sc >= cs) { cs = sc; memcpy(S, T, m * sizeof(int)); }
        }
        printf("n %d score-B0 %d per-pair %.4f (%lds)\n", m, cs, 2.0 * cs / m, (long)(time(NULL) - t0));
        if (m % 20 == 0) { printf("stack n=%d ", m); print_stack(S, m); }
        fflush(stdout);
    }
    printf("FINAL grow %s n=%d score-B0 %d per-pair %.4f\n", who, m, cs, 2.0 * cs / m);
    print_stack(S, m);
}

static void anneal(const char *who, int n, long iters) {
    static int cur[MAXN], best[MAXN], Q[MAXN];
    for (int i = 0; i < n; i++) cur[i] = i;
    for (int i = n - 1; i > 0; i--) { int j = irand(i + 1); int t = cur[i]; cur[i] = cur[j]; cur[j] = t; }
    int cs = play(who, cur, n) - hunter_B(cur, n), bs = cs;
    memcpy(best, cur, n * sizeof(int));
    time_t t0 = time(NULL);
    for (long it = 0; it < iters; it++) {
        double T = pow(0.03, (double)it / (double)(iters > 1 ? iters - 1 : 1));
        memcpy(Q, cur, n * sizeof(int));
        int i = irand(n), j = irand(n - 1);
        if (j >= i) j++;
        if (i > j) { int t = i; i = j; j = t; }
        double r = urand();
        if (r < 0.4) { int t = Q[i]; Q[i] = Q[j]; Q[j] = t; }
        else if (r < 0.7) { for (int a = i, b = j; a < b; a++, b--) { int t = Q[a]; Q[a] = Q[b]; Q[b] = t; } }
        else { int x = Q[i]; memmove(Q + i, Q + i + 1, (j - i) * sizeof(int)); Q[j] = x; }
        int sc = play(who, Q, n) - hunter_B(Q, n);
        if (sc >= cs || urand() < exp((sc - cs) / T)) {
            cs = sc;
            memcpy(cur, Q, n * sizeof(int));
            if (sc > bs) {
                bs = sc;
                memcpy(best, Q, n * sizeof(int));
                printf("it %ld best %d (%lds)\n", it, bs, (long)(time(NULL) - t0));
                fflush(stdout);
            }
        }
    }
    printf("FINAL anneal %s n=%d iters=%ld best score-B0 %d per-pair %.4f\n", who, n, iters, bs, 2.0 * bs / n);
    print_stack(best, n);
}

static int read_ints(int argc, char **argv, int from, int *P) {
    int n = 0;
    for (int i = from; i < argc; i++) P[n++] = atoi(argv[i]);
    return n;
}

int main(int argc, char **argv) {
    static int P[MAXN];
    if (argc < 3) { fprintf(stderr, "see the header for usage\n"); return 2; }
    if (!strcmp(argv[1], "play")) {
        int n = read_ints(argc, argv, 3, P);
        printf("%d\n", play(argv[2], P, n));
        return 0;
    }
    if (!strcmp(argv[1], "tape")) {
        int n = read_ints(argc, argv, 3, P);
        static Tape tp;
        int b2 = play2(argv[2], P, n, &tp);
        printf("best %d nu0 %.1f t %d r %d cuts", b2 / 2, hunter_nu2(P, n) / 2.0, g_arg_t, g_arg_r);
        for (int i = 0; i < g_arg_t; i++) printf(" %d", tp.cut[i]);
        printf("\n");
        return 0;
    }
    if (!strcmp(argv[1], "hardstuck")) {
        /* hardstuck N ITERS DMAX SEED: hill climbing over stacks of N (random swaps) for a stuck
         * position whose least non-losing repair is as long as possible (score 100 D - best) */
        int n = atoi(argv[2]); long iters = atol(argv[3]); int dmax = atoi(argv[4]);
        rs = 88172645463325252ULL ^ (uint64_t)atol(argv[5]);
        static int Q[MAXN];
        static St s;
        for (int i = 0; i < n; i++) P[i] = i;
        for (int i = n - 1; i > 0; i--) { int j = irand(i + 1), t = P[i]; P[i] = P[j]; P[j] = t; }
        #define HS_SCORE(arr, out) do { init_state(&s, arr, n); int ks_[2]; \
            if (s.r <= 1 || merges(&s, ks_)) out = -1000; else { int D_ = 1, b_ = -100; \
            for (; D_ <= dmax; D_++) { b_ = best_dphi(&s, D_, 0, -100); if (b_ >= 0) break; } \
            out = 100 * D_ - b_; } } while (0)
        int cur; HS_SCORE(P, cur);
        int best = cur;
        for (long it = 0; it < iters; it++) {
            memcpy(Q, P, n * sizeof(int));
            int a = irand(n), b = irand(n), t = Q[a]; Q[a] = Q[b]; Q[b] = t;
            if (irand(2)) { a = irand(n); b = irand(n); t = Q[a]; Q[a] = Q[b]; Q[b] = t; }
            int sc; HS_SCORE(Q, sc);
            if (sc >= cur) { cur = sc; memcpy(P, Q, n * sizeof(int)); }
            if (cur > best) {
                best = cur;
                printf("score %d (least D %d) :", cur, cur / 100);
                for (int i = 0; i < n; i++) printf(" %d", P[i]);
                printf("\n"); fflush(stdout);
            }
        }
        printf("FINAL best score %d\n", best);
        return 0;
    }
    if (!strcmp(argv[1], "ksafescan")) {
        /* ksafescan N TRIALS K DEPTH SEED: stuck positions reached by random flips at run
         * boundaries; count those that are not K-safe within DEPTH flips (and print some) */
        int n = atoi(argv[2]), trials = atoi(argv[3]), K = atoi(argv[4]), depth = atoi(argv[5]);
        rs = 88172645463325252ULL ^ (uint64_t)atol(argv[6]);
        static St s; long stuck = 0, bad = 0;
        for (int tr = 0; tr < trials; tr++) {
            for (int i = 0; i < n; i++) P[i] = i;
            for (int i = n - 1; i > 0; i--) { int j = irand(i + 1), t = P[i]; P[i] = P[j]; P[j] = t; }
            init_state(&s, P, n);
            int steps = irand(3 * n);
            for (int st = 0; st < steps && s.r > 1; st++) {
                int ks[2];
                if (!merges(&s, ks)) {
                    stuck++;
                    if (!ksafe2(&s, K, depth)) {
                        bad++;
                        if (bad <= 3) { printf("not %d-safe:", K); for (int i = 0; i < n; i++) printf(" %d", s.p[i]); printf("\n"); }
                    }
                }
                int cand[MAXN], c = 0;
                for (int k = 2; k <= n; k++) if (k == n || s.brk[k]) cand[c++] = k;
                if (!c) break;
                flip(&s, cand[irand(c)]);
            }
        }
        printf("n=%d K=%d depth=%d: %ld stuck positions, %ld not K-safe\n", n, K, depth, stuck, bad);
        return 0;
    }
    if (!strcmp(argv[1], "hardksafe")) {
        /* hardksafe N ITERS KMAX DEPTH SEED: hill climbing over stacks of N with a stuck top for
         * the smallest K such that the position is not K-safe (K <= KMAX) */
        int n = atoi(argv[2]); long iters = atol(argv[3]); int kmax = atoi(argv[4]), depth = atoi(argv[5]);
        rs = 88172645463325252ULL ^ (uint64_t)atol(argv[6]);
        static int Q[MAXN]; static St s;
        for (int i = 0; i < n; i++) P[i] = i;
        for (int i = n - 1; i > 0; i--) { int j = irand(i + 1), t = P[i]; P[i] = P[j]; P[j] = t; }
        /* score: K-safety failures dominate; otherwise the search effort to certify KMAX-safety */
        #define KS_SCORE(arr, out) do { init_state(&s, arr, n); int ks_[2]; \
            if (s.r <= 1 || merges(&s, ks_)) out = -1000000; else { int K_ = 1; \
            while (K_ <= kmax && ksafe2(&s, K_, depth)) K_++; \
            out = (K_ <= kmax) ? 1000000 * (kmax + 1 - K_) : (int)(ks_nodes < 999999 ? ks_nodes : 999999); } } while (0)
        int cur; KS_SCORE(P, cur);
        int best = cur;
        for (long it = 0; it < iters; it++) {
            memcpy(Q, P, n * sizeof(int));
            int a = irand(n), b = irand(n), t = Q[a]; Q[a] = Q[b]; Q[b] = t;
            if (irand(2)) { a = irand(n); b = irand(n); t = Q[a]; Q[a] = Q[b]; Q[b] = t; }
            int sc; KS_SCORE(Q, sc);
            if (sc >= cur) { cur = sc; memcpy(P, Q, n * sizeof(int)); }
            if (cur > best) {
                best = cur;
                if (cur >= 1000000) printf("NOT %d-safe:", kmax + 1 - cur / 1000000);
                else printf("hardest so far (%d search nodes):", cur);
                for (int i = 0; i < n; i++) printf(" %d", P[i]);
                printf("\n"); fflush(stdout);
            }
        }
        printf("FINAL best score %d (>= 1000000 means a position that is not K-safe)\n", best);
        return 0;
    }
    if (!strcmp(argv[1], "exhaustksafe")) {
        /* exhaustksafe N K DEPTH: every stack of N with top value 0 whose top is stuck: is it
         * K-safe within DEPTH flips? Prints the counts and the first few failures. */
        int n = atoi(argv[2]), K = atoi(argv[3]), depth = atoi(argv[4]), m = n - 1, rest[MAXN];
        long stuck = 0, bad = 0, maxnodes = 0;
        static St s;
        for (int i = 0; i < m; i++) rest[i] = i + 1;
        for (;;) {
            P[0] = 0;
            for (int i = 0; i < m; i++) P[i + 1] = rest[i];
            init_state(&s, P, n);
            int ks[2];
            if (s.r > 1 && !merges(&s, ks)) {
                stuck++;
                if (!(getenv("KS1") ? ksafe(&s, K, depth) : ksafe2(&s, K, depth))) {
                    bad++;
                    if (bad <= 5) { printf("not %d-safe:", K); for (int i = 0; i < n; i++) printf(" %d", P[i]); printf("\n"); }
                }
                if (ks_nodes > maxnodes) maxnodes = ks_nodes;
            }
            int i = m - 2;
            while (i >= 0 && rest[i] > rest[i + 1]) i--;
            if (i < 0) break;
            int j = m - 1;
            while (rest[j] < rest[i]) j--;
            int t = rest[i]; rest[i] = rest[j]; rest[j] = t;
            for (int a = i + 1, b2 = m - 1; a < b2; a++, b2--) { t = rest[a]; rest[a] = rest[b2]; rest[b2] = t; }
        }
        printf("n=%d K=%d depth=%d: %ld stuck stacks, %ld not K-safe, max search nodes %ld\n", n, K, depth, stuck, bad, maxnodes);
        return 0;
    }
    if (!strcmp(argv[1], "ksafeshow")) {
        /* ksafeshow K DEPTH v0 v1 ...: a witness block for K-safety with its step values */
        int K = atoi(argv[2]), depth = atoi(argv[3]);
        int n = read_ints(argc, argv, 4, P);
        static St s; init_state(&s, P, n);
        ks_nodes = 0;
        if (!kblock_rec(&s, K, 0, 0, depth, 0)) { printf("not %d-safe within %d flips\n", K, depth); return 0; }
        printf("witness (%d flips, %ld nodes):", kb_len, ks_nodes);
        for (int i = 0; i < kb_len; i++) {
            int k = kb_seq[i], glue = k < n && tadj(s.p[0], s.p[k], n);
            if (glue) { int e = edge_of(s.p[0], s.p[k], n), gl = gap_len(&s, e);
                        printf(" %+d", gl <= 2 ? 1 : (gl >= n ? 1 : 1 + dgpot(&s, e))); }
            else printf(" W");
            flip(&s, k);
        }
        printf("\n");
        return 0;
    }
    if (!strcmp(argv[1], "ksafefrac")) {
        /* ksafefrac N TRIALS K DEPTH SEED: for stuck positions reached by random flips, how many
         * first flips (out of all run boundaries) start a K-safe block: histogram of the fraction */
        int n = atoi(argv[2]), trials = atoi(argv[3]), K = atoi(argv[4]), depth = atoi(argv[5]);
        rs = 88172645463325252ULL ^ (uint64_t)atol(argv[6]);
        static St s; long hist[11] = {0}, minok = 1000000, tot = 0;
        for (int tr = 0; tr < trials; tr++) {
            for (int i = 0; i < n; i++) P[i] = i;
            for (int i = n - 1; i > 0; i--) { int j = irand(i + 1), t = P[i]; P[i] = P[j]; P[j] = t; }
            init_state(&s, P, n);
            int steps = irand(3 * n);
            for (int st = 0; st < steps && s.r > 1; st++) {
                int ks[2];
                if (!merges(&s, ks)) {
                    int ok = 0, all = 0;
                    for (int k = 2; k <= n; k++) {
                        if (k < n && !s.brk[k]) continue;
                        all++;
                        flip(&s, k);
                        ks_nodes = 0;
                        if (ksafe2_rec(&s, K, -1, 0, depth - 1)) ok++;
                        flip(&s, k);
                    }
                    hist[all ? 10 * ok / all : 0]++; tot++;
                    if (ok < minok) minok = ok;
                }
                int cand[MAXN], c = 0;
                for (int k = 2; k <= n; k++) if (k == n || s.brk[k]) cand[c++] = k;
                if (!c) break;
                flip(&s, cand[irand(c)]);
            }
        }
        printf("n=%d: %ld stuck positions; fewest good first flips %ld; fraction of good first flips by tenths:", n, tot, minok);
        for (int i = 0; i <= 10; i++) printf(" %ld", hist[i]);
        printf("\n");
        return 0;
    }
    if (!strcmp(argv[1], "firstflip")) {
        /* firstflip N TRIALS K DEPTH SEED: for stuck positions reached by random flips, does a
         * K-safe block exist that starts with the whole-stack flip? with flipping U alone? */
        int n = atoi(argv[2]), trials = atoi(argv[3]), K = atoi(argv[4]), depth = atoi(argv[5]);
        rs = 88172645463325252ULL ^ (uint64_t)atol(argv[6]);
        static St s; long tot = 0, okfull = 0, okU = 0;
        for (int tr = 0; tr < trials; tr++) {
            for (int i = 0; i < n; i++) P[i] = i;
            for (int i = n - 1; i > 0; i--) { int j = irand(i + 1), t = P[i]; P[i] = P[j]; P[j] = t; }
            init_state(&s, P, n);
            int steps = irand(3 * n);
            for (int st = 0; st < steps && s.r > 1; st++) {
                int ks[2];
                if (!merges(&s, ks)) {
                    tot++;
                    flip(&s, n); ks_nodes = 0; okfull += ksafe2_rec(&s, K, -1, 0, depth - 1); flip(&s, n);
                    int z = 0; while (z + 1 < n && !s.brk[z + 1]) z++;
                    if (z + 1 < n) { flip(&s, z + 1); ks_nodes = 0; okU += ksafe2_rec(&s, K, -1, 0, depth - 1); flip(&s, z + 1); }
                }
                int cand[MAXN], c = 0;
                for (int k = 2; k <= n; k++) if (k == n || s.brk[k]) cand[c++] = k;
                if (!c) break;
                flip(&s, cand[irand(c)]);
            }
        }
        printf("n=%d: %ld stuck positions; K-safe after the whole-stack flip %ld, after flipping the top run alone %ld\n", n, tot, okfull, okU);
        if (getenv("GREEDY")) { }
        return 0;
    }
    if (!strcmp(argv[1], "greedyscan")) {
        /* greedyscan N TRIALS K SEED: stuck positions reached by random flips: for how many does
         * some first flip followed by the greedy continuation succeed, and how many first flips */
        int n = atoi(argv[2]), trials = atoi(argv[3]), K = atoi(argv[4]);
        rs = 88172645463325252ULL ^ (uint64_t)atol(argv[5]);
        static St s; long tot = 0, some = 0, fracsum10 = 0, shown = 0;
        for (int tr = 0; tr < trials; tr++) {
            for (int i = 0; i < n; i++) P[i] = i;
            for (int i = n - 1; i > 0; i--) { int j = irand(i + 1), t = P[i]; P[i] = P[j]; P[j] = t; }
            init_state(&s, P, n);
            int steps = irand(3 * n);
            for (int st = 0; st < steps && s.r > 1; st++) {
                int ks[2];
                if (!merges(&s, ks)) {
                    tot++;
                    int ok = 0, all = 0;
                    for (int k = 2; k <= n; k++) {
                        if (k < n && !s.brk[k]) continue;
                        all++;
                        flip(&s, k);
                        ok += greedy_block(&s, K, -1, 6 * K);
                        flip(&s, k);
                    }
                    if (ok) some++;
                    else if (shown++ < 3) { printf("no greedy block:"); for (int i = 0; i < n; i++) printf(" %d", s.p[i]); printf("\n"); }
                    fracsum10 += all ? 10 * ok / all : 0;
                }
                int cand[MAXN], c = 0;
                for (int k = 2; k <= n; k++) if (k == n || s.brk[k]) cand[c++] = k;
                if (!c) break;
                flip(&s, cand[irand(c)]);
            }
        }
        printf("n=%d K=%d: %ld stuck positions, some first flip works for %ld; mean fraction of good first flips %.2f\n",
               n, K, tot, some, tot ? fracsum10 / 10.0 / tot : 0);
        return 0;
    }
    if (!strcmp(argv[1], "resetevents")) {
        /* resetevents SEEDS stack: event strings (R reset, L lift after a reset, N natural +1,
         * F free repair glue, - losing glue) and the worst outstanding debt */
        int S = atoi(argv[2]);
        int n = read_ints(argc, argv, 3, P);
        int worst = 0; long two = 0;
        for (int sd = 1; sd <= S; sd++) {
            long f, ph; reset_play(P, n, (uint64_t)sd, &f, &ph, NULL);
            int run = 0;
            for (int i = 0; i < g_nev; i++) {
                char c = g_ev[i];
                if (c == 'R' || c == 'L' || c == '-') { run++; if (run > worst) worst = run; if (run >= 2) two++; }
                else if (c == 'N') run = run > 0 ? run - 1 : 0;
            }
            if (sd <= 2) { g_ev[g_nev] = 0; printf("seed %d: %s\n", sd, g_ev); }
        }
        printf("worst outstanding debt (losses minus natural +1s, floored at 0): %d; times it reached 2 or more: %ld\n", worst, two);
        return 0;
    }
    if (!strcmp(argv[1], "resettrack")) {
        /* resettrack SEEDS stack: for every reset, how the junction at its stuck top was glued
         * later (naturally or in a repair), and whether junctions repeat */
        int S = atoi(argv[2]);
        int n = read_ints(argc, argv, 3, P);
        long nat = 0, rep = 0, tot = 0, repeats = 0;
        g_rs_track = 1;
        for (int sd = 1; sd <= S; sd++) {
            long f, ph; reset_play(P, n, (uint64_t)sd, &f, &ph, NULL);
            for (int i = 0; i < g_rs_n; i++) {
                tot++;
                if (g_rs_how[g_rs_edge[i]] == 1) nat++; else if (g_rs_how[g_rs_edge[i]] == 2) rep++;
                for (int j = 0; j < i; j++) if (g_rs_edge[j] == g_rs_edge[i]) { repeats++; break; }
            }
        }
        printf("resets %ld: junction later glued naturally %ld, in a repair %ld; repeated junctions %ld\n", tot, nat, rep, repeats);
        return 0;
    }
    if (!strcmp(argv[1], "resetplay")) {
        /* resetplay SEEDS v0 v1 ...: the reset player: flips/n, resets/n, potential total */
        int S = atoi(argv[2]);
        int n = read_ints(argc, argv, 3, P);
        double tf = 0, tr = 0, tp = 0;
        for (int sd = 1; sd <= S; sd++) { long f, ph; tr += reset_play(P, n, (uint64_t)sd, &f, &ph, NULL); tf += f; tp += ph; }
        printf("n %d flips/n %.4f resets/n %.4f mean step total %.1f\n", n, tf / S / n, tr / S / n, tp / S);
        return 0;
    }
    if (!strcmp(argv[1], "fhscan")) {
        /* fhscan N DMAX: every stack of N with top value 0 whose top run is stuck and has no free
         * one-waste repair: histogram of the shortest non-losing length, and for the shortest
         * sequences, the role of the first lifted run (U itself, the run below U, v's run, W, the
         * run below W, other) */
        int n = atoi(argv[2]), dmax = atoi(argv[3]), m = n - 1, rest[MAXN];
        long hist[16] = {0}, role[8] = {0}, cnt = 0;
        static St s;
        for (int i = 0; i < m; i++) rest[i] = i + 1;
        for (;;) {
            P[0] = 0;
            for (int i = 0; i < m; i++) P[i + 1] = rest[i];
            init_state(&s, P, n);
            int ks[2];
            if (s.r > 1 && !merges(&s, ks) && best_dphi(&s, 2, 0, -100) < 0) {
                cnt++;
                int D;
                for (D = 3; D <= dmax; D++) { bs_best = -100; bs_len = 0; best_seq_rec(&s, D, 0, 0); if (bs_best >= 0) break; }
                hist[D > dmax ? dmax + 1 : D]++;
                if (D <= dmax) {
                    int z = 0; while (z + 1 < n && !s.brk[z + 1]) z++;
                    int x = s.p[0], b = s.p[z];
                    int w = (x + 1) % n; if (z > 0 && s.pos[w] == 1) w = (x + n - 1) % n;
                    int v = (b + 1) % n; if (z > 0 && s.pos[v] == z - 1) v = (b + n - 1) % n;
                    int k0 = bs_seq[0], lifted = s.p[k0 - 1];
                    int pw = s.pos[w], wz = pw; while (wz + 1 < n && !s.brk[wz + 1]) wz++;
                    int r;
                    if (k0 == z + 1) r = 0;
                    else if (k0 - 1 == s.pos[v] || (s.pos[v] <= k0 - 1 && (k0 == n || s.brk[k0]) && lifted == v)) r = 2;
                    else if (k0 - 1 == wz) r = 3;
                    else if (k0 - 1 > wz && (k0 - 1 - wz) <= 3) r = 4;
                    else if (k0 - 1 > z && k0 - 1 <= z + 3) r = 1;
                    else r = 5;
                    role[r]++;
                }
            }
            int i = m - 2;
            while (i >= 0 && rest[i] > rest[i + 1]) i--;
            if (i < 0) break;
            int j = m - 1;
            while (rest[j] < rest[i]) j--;
            int t = rest[i]; rest[i] = rest[j]; rest[j] = t;
            for (int a = i + 1, b2 = m - 1; a < b2; a++, b2--) { t = rest[a]; rest[a] = rest[b2]; rest[b2] = t; }
        }
        printf("n=%d: %ld stuck stacks without a free one-waste repair; shortest non-losing length:", n, cnt);
        for (int D = 3; D <= dmax + 1; D++) printf(" %s%d:%ld", D > dmax ? ">" : "", D > dmax ? dmax : D, hist[D]);
        printf("\n  first flip of a shortest one: U alone %ld, near below U %ld, lift v %ld, lift W %ld, just below W %ld, other %ld\n",
               role[0], role[1], role[2], role[3], role[4], role[5]);
        return 0;
    }
    if (!strcmp(argv[1], "twoblock")) {
        /* twoblock N ITERS DMAX SEED: hill climbing in the family "[4 5] on top, [2 3] below it
         * with 2 above 3, every other value loose and no other adjacency" for the longest
         * shortest non-losing repair (at most DMAX; DMAX + 1 means none found) */
        int n = atoi(argv[2]); long iters = atol(argv[3]); int dmax = atoi(argv[4]);
        rs = 88172645463325252ULL ^ (uint64_t)atol(argv[5]);
        static int Q[MAXN], L[MAXN]; static St s;
        int nl = 0; for (int v = 0; v < n; v++) if (v < 2 || v > 5) L[nl++] = v;
        /* layout: positions 0,1 = 4,5; the pair 2,3 is inserted after loose index ip */
        #define TB_BUILD(arr, lo, ip) do { int q_ = 0; arr[q_++] = 4; arr[q_++] = 5; \
            for (int i_ = 0; i_ < nl; i_++) { if (i_ == ip) { arr[q_++] = 2; arr[q_++] = 3; } arr[q_++] = lo[i_]; } \
            if (ip >= nl) { arr[q_++] = 2; arr[q_++] = 3; } } while (0)
        #define TB_SCORE(arr, out) do { init_state(&s, arr, n); int ks_[2]; \
            if (s.r != n - 2 || merges(&s, ks_)) out = -1; else { int D_ = 1, b_ = -100; \
            for (; D_ <= dmax; D_++) { b_ = best_dphi(&s, D_, 0, -100); if (b_ >= 0) break; } out = D_; } } while (0)
        int ip = 1 + irand(nl - 1), cur = -1, best = -1;
        for (int tries = 0; tries < 1000 && cur < 0; tries++) {
            for (int i = nl - 1; i > 0; i--) { int j = irand(i + 1), t = L[i]; L[i] = L[j]; L[j] = t; }
            TB_BUILD(P, L, ip); TB_SCORE(P, cur);
        }
        best = cur;
        static int L2[MAXN];
        for (long it = 0; it < iters; it++) {
            memcpy(L2, L, nl * sizeof(int));
            int ip2 = ip;
            if (irand(4) == 0) ip2 = 1 + irand(nl - 1);
            else { int a = irand(nl), b = irand(nl), t = L2[a]; L2[a] = L2[b]; L2[b] = t; }
            TB_BUILD(Q, L2, ip2);
            int sc; TB_SCORE(Q, sc);
            if (sc >= cur) { cur = sc; memcpy(L, L2, nl * sizeof(int)); ip = ip2; }
            if (cur > best) {
                best = cur; TB_BUILD(P, L, ip);
                printf("least non-losing length %d%s:", cur, cur > dmax ? " (none found)" : "");
                for (int i = 0; i < n; i++) printf(" %d", P[i]);
                printf("\n"); fflush(stdout);
            }
        }
        printf("FINAL n=%d longest least length %d\n", n, best);
        return 0;
    }
    if (!strcmp(argv[1], "hlemma")) {
        /* hlemma N: every stack of N with top value 0 whose top run is stuck: compare "no flip is
         * followed by a glue worth +1" with Lemma H's condition; also count hostile stacks */
        int n = atoi(argv[2]), m = n - 1, rest[MAXN];
        long stuck = 0, hostile = 0, disagree = 0, lemma_r = 0;
        static St s;
        for (int i = 0; i < m; i++) rest[i] = i + 1;
        for (;;) {
            P[0] = 0;
            for (int i = 0; i < m; i++) P[i + 1] = rest[i];
            init_state(&s, P, n);
            int ks[2];
            if (s.r > 1 && !merges(&s, ks)) {
                stuck++;
                int a = !free_repair_exists(&s), b = hostile_by_lemma(&s);
                hostile += a;
                if (a) {
                    /* Lemma R: flipping the top run alone is followed by an end glue in an odd gap of
                     * length >= 3 onto a single value */
                    int z = 0;
                    while (z + 1 < n && !s.brk[z + 1]) z++;
                    flip(&s, z + 1);
                    int c2 = merges(&s, ks), okr = 0;
                    for (int j = 0; j < c2; j++) {
                        int k2 = ks[j], gl = gap_len(&s, edge_of(s.p[0], s.p[k2], n));
                        int single = (k2 + 1 >= n || s.brk[k2 + 1]);
                        if (z > 0 && single && gl >= 3 && (gl & 1)) okr = 1;
                    }
                    flip(&s, z + 1);
                    lemma_r += okr;
                }
                if (a != b && ++disagree <= 5) {
                    printf("disagree (search %d, lemma %d):", a, b);
                    for (int i = 0; i < n; i++) printf(" %d", P[i]);
                    printf("\n");
                }
            }
            int i = m - 2;
            while (i >= 0 && rest[i] > rest[i + 1]) i--;
            if (i < 0) break;
            int j = m - 1;
            while (rest[j] < rest[i]) j--;
            int t = rest[i]; rest[i] = rest[j]; rest[j] = t;
            for (int a2 = i + 1, b2 = m - 1; a2 < b2; a2++, b2--) { t = rest[a2]; rest[a2] = rest[b2]; rest[b2] = t; }
        }
        printf("n=%d: %ld stuck stacks, %ld fully hostile, %ld disagreements with Lemma H; Lemma R holds at %ld\n", n, stuck, hostile, disagree, lemma_r);
        return 0;
    }
    if (getenv("ADVMASK")) m11_adv_mask = atoi(getenv("ADVMASK"));
    if (getenv("ALLRESTART")) m11_all_restarts = atoi(getenv("ALLRESTART"));
    if (getenv("TYPEW")) sscanf(getenv("TYPEW"), "%lf,%lf,%lf", &type_al, &type_be, &type_ga);
    if (!strcmp(argv[1], "m11play")) {
        /* m11play K v0 v1 ...: mode 11 replayed from its move list, mean over K seeds of fully
         * hostile positions, natural presentations and flips per n (to compare with repstat 11) */
        int K = atoi(argv[2]), n = read_ints(argc, argv, 3, P);
        static St s;
        long h = 0, nn = 0, f = 0;
        for (int k = 1; k <= K; k++) {
            init_state(&s, P, n);
            m11_rs = 0x9E3779B97F4A7C15ULL * (k + 7);
            m11_rollout(&s, 4 * n, &h, &nn, &f);
        }
        double d = (double)K * n;
        printf("fully hostile %.4f natural %.4f flips %.4f (per n)\n", h / d, nn / d, f / d);
        return 0;
    }
    if (!strcmp(argv[1], "advcoin")) {
        /* advcoin LAMBDA M D SEEDS v0 v1 ...: the adversary picks mode 11's coins */
        double lambda = atof(argv[2]);
        int M = atoi(argv[3]), D = atoi(argv[4]), K = atoi(argv[5]), n = read_ints(argc, argv, 6, P);
        double sc = start_cost(P, n);
        if (getenv("FRESHADV")) m11_fresh_adv = 1;
        if (getenv("STEPADV")) m11_obj_steps = 1;
        for (int k = 1; k <= K; k++) {
            long H, N, F;
            m11_fresh_count = 0;
            memset(m11_jstat, 0, sizeof m11_jstat);
            memset(m11_tenths, 0, sizeof m11_tenths);
            m11_adversary(P, n, lambda, M, D, (uint64_t)k, &H, &N, &F);
            printf("stalls %ld single %ld junctions %ld glues %ld (stalls per junction %.3f) pairs %ld after-restart %ld restarts %ld oddends %ld ", m11_jstat[0], m11_jstat[1], m11_jstat[2], m11_jstat[3],
                   m11_jstat[2] ? (double)m11_jstat[0] / m11_jstat[2] : 0.0, m11_jstat[4], m11_jstat[5], m11_jstat[6], m11_jstat[7]);
            printf("fresh %.4f ", m11_fresh_count / (double)n);
            printf("tenths");
            for (int t = 0; t < 10; t++) printf(" %ld", m11_tenths[t]);
            printf(" ");
            printf("seed %d: fully hostile %.4f natural %.4f flips %.4f; start_cost + H - N + 6 = %.4f n (18/11 = 1.636); potential loss %.4f n, start_cost + loss = %.4f n\n",
                   k, H / (double)n, N / (double)n, F / (double)n, (sc + H - N + 6) / n, -m11_steps / (double)n, (sc - m11_steps) / n);
        }
        return 0;
    }
    if (!strcmp(argv[1], "fhgaps")) {
        /* fhgaps LAMBDA M D SEEDS v0 v1 ...: glues between consecutive fully hostile positions of
         * mode 11 (M = 0: its own coins; M > 0: the adversary of advcoin) */
        double lambda = atof(argv[2]);
        int M = atoi(argv[3]), D = atoi(argv[4]), K = atoi(argv[5]), n = read_ints(argc, argv, 6, P);
        double h = 0;
        for (int k = 1; k <= K; k++) { long H, N, F; m11_adversary(P, n, lambda, M, D, (uint64_t)k, &H, &N, &F); h += H; }
        printf("fully hostile %.4f per n; first one after start: ", h / K / n);
        for (int g = 0; g < 64; g++) if (m11_gap_hist[0][g]) printf(" %d glues:%ld", g, m11_gap_hist[0][g]);
        if (m11_q_n) {
            printf("restart chain: %ld fully hostile positions, mean chance %.3f, max %.3f that a uniform restart's next stuck position is fully hostile; histogram by tenths:", m11_q_n, m11_q_sum / m11_q_n, m11_q_max);
            for (int i = 0; i <= 10; i++) printf(" %ld", m11_q_hist[i]);
            printf("\n");
        }
        if (m11_qf_n) {
            printf("free repairs: %ld stuck positions, mean chance %.3f, max %.3f that the next stuck position is fully hostile; histogram by tenths:", m11_qf_n, m11_qf_sum / m11_qf_n, m11_qf_max);
            for (int i = 0; i <= 10; i++) printf(" %ld", m11_qf_hist[i]);
            printf("\n");
        }
        const char *pn[3] = {"start", "free repair", "fully hostile"};
        for (int p = 0; p < 3; p++)
            printf("previous stuck position %s: by natural presentations since it 0:%ld 1:%ld 2:%ld 3+:%ld\n", pn[p],
                   m11_appr[p][0], m11_appr[p][1], m11_appr[p][2], m11_appr[p][3]);
        printf("glues since the previous one:");
        for (int g = 0; g < 64; g++) if (m11_gap_hist[1][g]) printf(" %d:%ld", g, m11_gap_hist[1][g]);
        printf("\n");
        return 0;
    }
    if (!strcmp(argv[1], "chainex")) {
        /* chainex N: every fully hostile stack of N with top value 0: the chance q that a uniform
         * restart's next stuck position is fully hostile, worst case by number of runs; and the same
         * for stuck stacks with a free repair */
        int n = atoi(argv[2]), m = n - 1, rest[MAXN];
        static St s;
        static M11Move mv[2 * MAXN + 4];
        double qmax[MAXN + 1] = {0}, qfmax[MAXN + 1] = {0}, qsum[MAXN + 1] = {0}, qfsum[MAXN + 1] = {0};
        long cnt[MAXN + 1] = {0}, cntf[MAXN + 1] = {0};
        static int arg[MAXN + 1][MAXN], argf[MAXN + 1][MAXN];
        for (int i = 0; i < m; i++) rest[i] = i + 1;
        for (;;) {
            P[0] = 0;
            for (int i = 0; i < m; i++) P[i + 1] = rest[i];
            init_state(&s, P, n);
            int ks[2];
            if (s.r > 1 && !merges(&s, ks)) {
                int mm = m11_moves(&s, mv), r = s.r;
                if (mv[0].restart) {
                    double q = 0;
                    for (int j = 0; j < mm; j++) { flip(&s, mv[j].k1); q += m11_next_fh(&s, 0); flip(&s, mv[j].k1); }
                    q /= mm; cnt[r]++; qsum[r] += q;
                    if (q > qmax[r] || cnt[r] == 1) { qmax[r] = q; memcpy(arg[r], P, n * sizeof(int)); }
                } else {
                    double q = 0;
                    for (int j = 0; j < mm; j++) {
                        flip(&s, mv[j].k1); flip(&s, mv[j].k2); q += m11_next_fh(&s, 0); flip(&s, mv[j].k2); flip(&s, mv[j].k1);
                    }
                    q /= mm; cntf[r]++; qfsum[r] += q;
                    if (q > qfmax[r] || cntf[r] == 1) { qfmax[r] = q; memcpy(argf[r], P, n * sizeof(int)); }
                }
            }
            int i = m - 2;
            while (i >= 0 && rest[i] > rest[i + 1]) i--;
            if (i < 0) break;
            int j = m - 1;
            while (rest[j] < rest[i]) j--;
            int t = rest[i]; rest[i] = rest[j]; rest[j] = t;
            for (int a2 = i + 1, b2 = m - 1; a2 < b2; a2++, b2--) { t = rest[a2]; rest[a2] = rest[b2]; rest[b2] = t; }
        }
        for (int r = 2; r <= n; r++) {
            if (cnt[r]) {
                printf("n=%d runs %d: %ld fully hostile, restart chain mean %.3f max %.3f at", n, r, cnt[r], qsum[r] / cnt[r], qmax[r]);
                for (int i = 0; i < n; i++) printf(" %d", arg[r][i]);
                printf("\n");
            }
            if (cntf[r]) {
                printf("n=%d runs %d: %ld stuck with a free repair, chain mean %.4f max %.3f at", n, r, cntf[r], qfsum[r] / cntf[r], qfmax[r]);
                for (int i = 0; i < n; i++) printf(" %d", argf[r][i]);
                printf("\n");
            }
        }
        return 0;
    }
    if (!strcmp(argv[1], "hardchain")) {
        /* hardchain N ITERS SEED: hill climbing over fully hostile stacks of N (not necessarily
         * reachable in a play) for the largest chance q that a uniform restart's next stuck
         * position is fully hostile */
        int n = atoi(argv[2]);
        long iters = atol(argv[3]);
        rs = 0x9E3779B97F4A7C15ULL * (uint64_t)(atol(argv[4]) + 1);
        static St s;
        static int cur[MAXN], Q[MAXN], best[MAXN];
        static M11Move mv[2 * MAXN + 4];
        double cq = -1, bq = -1;
        long tries = 0;
        while (cq < 0) {                                /* a random fully hostile start */
            for (int i = 0; i < n; i++) cur[i] = i;
            for (int i = n - 1; i > 0; i--) { int j = irand(i + 1); int t = cur[i]; cur[i] = cur[j]; cur[j] = t; }
            init_state(&s, cur, n);
            int ks[2];
            tries++;
            if (s.r > 1 && !merges(&s, ks)) {
                int m = m11_moves(&s, mv);
                if (mv[0].restart) { cq = 0; for (int j = 0; j < m; j++) { flip(&s, mv[j].k1); cq += m11_next_fh(&s, 0); flip(&s, mv[j].k1); } cq /= m; }
            }
        }
        printf("start after %ld random stacks, q %.3f\n", tries, cq);
        bq = cq; memcpy(best, cur, n * sizeof(int));
        for (long it = 0; it < iters; it++) {
            memcpy(Q, cur, n * sizeof(int));
            int i = irand(n), j = irand(n - 1);
            if (j >= i) j++;
            if (i > j) { int t = i; i = j; j = t; }
            double u = urand();
            if (u < 0.4) { int t = Q[i]; Q[i] = Q[j]; Q[j] = t; }
            else if (u < 0.7) { for (int a = i, b = j; a < b; a++, b--) { int t = Q[a]; Q[a] = Q[b]; Q[b] = t; } }
            else { int x = Q[i]; memmove(Q + i, Q + i + 1, (j - i) * sizeof(int)); Q[j] = x; }
            init_state(&s, Q, n);
            int ks[2];
            if (s.r <= 1 || merges(&s, ks)) continue;
            int m = m11_moves(&s, mv);
            if (!mv[0].restart) continue;
            double q = 0;
            for (int j2 = 0; j2 < m; j2++) { flip(&s, mv[j2].k1); q += m11_next_fh(&s, 0); flip(&s, mv[j2].k1); }
            q /= m;
            if (q >= cq) {
                cq = q; memcpy(cur, Q, n * sizeof(int));
                if (q > bq) { bq = q; memcpy(best, Q, n * sizeof(int)); printf("it %ld q %.4f runs %d restarts %d\n", it, q, s.r, m); fflush(stdout); }
            }
        }
        printf("FINAL hardchain n=%d q %.4f at", n, bq);
        for (int i = 0; i < n; i++) printf(" %d", best[i]);
        printf("\n");
        return 0;
    }
    if (!strcmp(argv[1], "chainlen")) {
        /* chainlen N: every stuck stack of N with top value 0: the expected length of the chain of
         * glues after a uniform restart (mode 13), smallest and mean by number of runs, and how many
         * are below 11/7; the same after mode 11's move (free repair, or restart if fully hostile) */
        int n = atoi(argv[2]), m = n - 1, rest[MAXN];
        static St s;
        double mn[MAXN + 1], sm[MAXN + 1], mn11[MAXN + 1], sm11[MAXN + 1];
        long cnt[MAXN + 1] = {0}, low[MAXN + 1] = {0}, low11[MAXN + 1] = {0};
        static int arg[MAXN + 1][MAXN];
        for (int r = 0; r <= n; r++) { mn[r] = mn11[r] = 1e9; sm[r] = sm11[r] = 0; }
        for (int i = 0; i < m; i++) rest[i] = i + 1;
        for (;;) {
            P[0] = 0;
            for (int i = 0; i < m; i++) P[i + 1] = rest[i];
            init_state(&s, P, n);
            int ks[2];
            if (s.r > 1 && !merges(&s, ks)) {
                double f, e = m13_restart_chain_len(&s, &f);
                if (f < 0) f = e;                       /* fully hostile: mode 11 restarts too */
                int r = s.r;
                cnt[r]++; sm[r] += e; sm11[r] += f;
                if (e < mn[r]) { mn[r] = e; memcpy(arg[r], P, n * sizeof(int)); }
                if (f < mn11[r]) mn11[r] = f;
                low[r] += e < 11.0 / 7; low11[r] += f < 11.0 / 7;
            }
            int i = m - 2;
            while (i >= 0 && rest[i] > rest[i + 1]) i--;
            if (i < 0) break;
            int j = m - 1;
            while (rest[j] < rest[i]) j--;
            int t = rest[i]; rest[i] = rest[j]; rest[j] = t;
            for (int a2 = i + 1, b2 = m - 1; a2 < b2; a2++, b2--) { t = rest[a2]; rest[a2] = rest[b2]; rest[b2] = t; }
        }
        for (int r = 2; r <= n; r++) if (cnt[r]) {
            printf("n=%d runs %d: %ld stuck; restart chain length min %.3f mean %.3f, below 11/7: %ld; mode 11 min %.3f mean %.3f, below 11/7: %ld; worst",
                   n, r, cnt[r], mn[r], sm[r] / cnt[r], low[r], mn11[r], sm11[r] / cnt[r], low11[r]);
            for (int i = 0; i < n; i++) printf(" %d", arg[r][i]);
            printf("\n");
        }
        return 0;
    }
    if (!strcmp(argv[1], "chainlenpos")) {
        /* chainlenpos v0 v1 ...: at a stuck stack, the expected chain length after a uniform restart
         * (mode 13) and after mode 11's move */
        int n = read_ints(argc, argv, 2, P), ks[2];
        static St s;
        init_state(&s, P, n);
        if (s.r <= 1 || merges(&s, ks)) { printf("not stuck\n"); return 0; }
        double f, e = m13_restart_chain_len(&s, &f), v11, v = m13_restart_chain_val(&s, &v11);
        printf("runs %d: restart chain length %.4f, mode 11 %.4f; chain value with the wasted flip: restart %.4f, mode 11 %.4f\n",
               s.r, e, f < 0 ? e : f, v, v11);
        return 0;
    }
    if (!strcmp(argv[1], "hardlen")) {
        /* hardlen N MINRUNS ITERS SEED: hill climbing over stuck stacks of N with at least MINRUNS runs
         * for the smallest expected chain length after a uniform restart */
        int n = atoi(argv[2]), R = atoi(argv[3]);
        long iters = atol(argv[4]);
        rs = 0x9E3779B97F4A7C15ULL * (uint64_t)(atol(argv[5]) + 1);
        static St s;
        static int cur[MAXN], Q[MAXN], best[MAXN];
        double ce = 1e9, be = 1e9;
        while (ce > 1e8) {
            for (int i = 0; i < n; i++) cur[i] = i;
            for (int i = n - 1; i > 0; i--) { int j = irand(i + 1); int t = cur[i]; cur[i] = cur[j]; cur[j] = t; }
            init_state(&s, cur, n);
            int ks[2];
            if (s.r >= R && !merges(&s, ks)) ce = hardlen_obj(&s);
        }
        be = ce; memcpy(best, cur, n * sizeof(int));
        for (long it = 0; it < iters; it++) {
            memcpy(Q, cur, n * sizeof(int));
            int i = irand(n), j = irand(n - 1);
            if (j >= i) j++;
            if (i > j) { int t = i; i = j; j = t; }
            double u = urand();
            if (u < 0.4) { int t = Q[i]; Q[i] = Q[j]; Q[j] = t; }
            else if (u < 0.7) { for (int a = i, b = j; a < b; a++, b--) { int t = Q[a]; Q[a] = Q[b]; Q[b] = t; } }
            else { int x = Q[i]; memmove(Q + i, Q + i + 1, (j - i) * sizeof(int)); Q[j] = x; }
            init_state(&s, Q, n);
            int ks[2];
            if (s.r < R || merges(&s, ks)) continue;
            double e = hardlen_obj(&s);
            if (e > 1e8) continue;
            if (e <= ce) {
                ce = e; memcpy(cur, Q, n * sizeof(int));
                if (e < be) { be = e; memcpy(best, Q, n * sizeof(int)); printf("it %ld chain %.4f runs %d\n", it, e, s.r); fflush(stdout); }
            }
        }
        printf("FINAL hardlen n=%d minruns %d chain %.4f at", n, R, be);
        for (int i = 0; i < n; i++) printf(" %d", best[i]);
        printf("\n");
        return 0;
    }
    if (!strcmp(argv[1], "chainval")) {
        /* chainval N: every stuck stack of N with top value 0: expected value of a wasted flip plus the
         * chain of glues after it (mode 13's uniform restart; mode 11's move), smallest by runs */
        int n = atoi(argv[2]), m = n - 1, rest[MAXN];
        static St s;
        double mn[MAXN + 1], mn11[MAXN + 1], sm[MAXN + 1], sm11[MAXN + 1];
        long cnt[MAXN + 1] = {0}, neg[MAXN + 1] = {0}, neg11[MAXN + 1] = {0};
        static int arg[MAXN + 1][MAXN], arg11[MAXN + 1][MAXN];
        for (int r = 0; r <= n; r++) { mn[r] = mn11[r] = 1e9; sm[r] = sm11[r] = 0; }
        for (int i = 0; i < m; i++) rest[i] = i + 1;
        for (;;) {
            P[0] = 0;
            for (int i = 0; i < m; i++) P[i + 1] = rest[i];
            init_state(&s, P, n);
            int ks[2];
            if (s.r > 1 && !merges(&s, ks)) {
                double f, e = m13_restart_chain_val(&s, &f);
                int r = s.r;
                cnt[r]++; sm[r] += e; sm11[r] += f; neg[r] += e < -3.0 / 22; neg11[r] += f < -3.0 / 22;
                if (e < mn[r]) { mn[r] = e; memcpy(arg[r], P, n * sizeof(int)); }
                if (f < mn11[r]) { mn11[r] = f; memcpy(arg11[r], P, n * sizeof(int)); }
            }
            int i = m - 2;
            while (i >= 0 && rest[i] > rest[i + 1]) i--;
            if (i < 0) break;
            int j = m - 1;
            while (rest[j] < rest[i]) j--;
            int t = rest[i]; rest[i] = rest[j]; rest[j] = t;
            for (int a2 = i + 1, b2 = m - 1; a2 < b2; a2++, b2--) { t = rest[a2]; rest[a2] = rest[b2]; rest[b2] = t; }
        }
        for (int r = 2; r <= n; r++) if (cnt[r]) {
            printf("n=%d runs %d: %ld stuck; restart: min %.3f mean %.3f below -3/22: %ld at", n, r, cnt[r], mn[r], sm[r] / cnt[r], neg[r]);
            for (int i = 0; i < n; i++) printf(" %d", arg[r][i]);
            printf("; mode 11: min %.3f mean %.3f below -3/22: %ld at", mn11[r], sm11[r] / cnt[r], neg11[r]);
            for (int i = 0; i < n; i++) printf(" %d", arg11[r][i]);
            printf("\n");
        }
        return 0;
    }
    if (!strcmp(argv[1], "chaincred")) {
        /* chaincred N [B D]: every stuck stack of N with top value 0: expected credits of the chain after
         * mode 13's uniform restart and after mode 11's move (a glue worth +1 earns 1, worth 0 earns B,
         * worth -1 earns D; default 3/11 and -5/11): smallest by runs, and how many fall below 1 */
        int n = atoi(argv[2]), m = n - 1, rest[MAXN];
        if (argc > 4) { cred_b = atof(argv[3]); cred_d = atof(argv[4]); }
        static St s;
        double mn[MAXN + 1], mn11[MAXN + 1], mnfh[MAXN + 1];
        long cnt[MAXN + 1] = {0}, low[MAXN + 1] = {0}, low11[MAXN + 1] = {0}, cfh[MAXN + 1] = {0};
        static int arg[MAXN + 1][MAXN], arg11[MAXN + 1][MAXN];
        for (int r = 0; r <= n; r++) mn[r] = mn11[r] = mnfh[r] = 1e9;
        for (int i = 0; i < m; i++) rest[i] = i + 1;
        for (;;) {
            P[0] = 0;
            for (int i = 0; i < m; i++) P[i + 1] = rest[i];
            init_state(&s, P, n);
            int ks[2];
            if (s.r > 1 && !merges(&s, ks)) {
                double f; int fh;
                double e = m13_restart_cred(&s, &f, &fh);
                int r = s.r;
                cnt[r]++; low[r] += e < 1 - 1e-9; low11[r] += f < 1 - 1e-9; cfh[r] += fh;
                if (e < mn[r]) { mn[r] = e; memcpy(arg[r], P, n * sizeof(int)); }
                if (f < mn11[r]) { mn11[r] = f; memcpy(arg11[r], P, n * sizeof(int)); }
                if (fh && f < mnfh[r]) mnfh[r] = f;
            }
            int i = m - 2;
            while (i >= 0 && rest[i] > rest[i + 1]) i--;
            if (i < 0) break;
            int j = m - 1;
            while (rest[j] < rest[i]) j--;
            int t = rest[i]; rest[i] = rest[j]; rest[j] = t;
            for (int a2 = i + 1, b2 = m - 1; a2 < b2; a2++, b2--) { t = rest[a2]; rest[a2] = rest[b2]; rest[b2] = t; }
        }
        for (int r = 2; r <= n; r++) if (cnt[r]) {
            printf("n=%d runs %d: %ld stuck (%ld fully hostile); restart: min %.3f, below 1: %ld; mode 11: min %.3f (hostile %.3f), below 1: %ld; worst for mode 11",
                   n, r, cnt[r], cfh[r], mn[r], low[r], mn11[r], cfh[r] ? mnfh[r] : 0.0, low11[r]);
            for (int i = 0; i < n; i++) printf(" %d", arg11[r][i]);
            printf("\n");
        }
        return 0;
    }
    if (!strcmp(argv[1], "chaintypes")) {
        /* chaintypes v0 v1 ...: at a stuck stack, expected glue types in the chain after mode 11's move
         * and after mode 13's uniform restart (junction, split, even end, odd end, odd into two even) */
        int n = read_ints(argc, argv, 2, P), ks[2];
        static St s;
        double c[5], d[5];
        init_state(&s, P, n);
        if (s.r <= 1 || merges(&s, ks)) { printf("not stuck\n"); return 0; }
        int fh = m11_move_types(&s, c, 0);
        m11_move_types(&s, d, 1);
        printf("runs %d%s: mode 11 %.4f %.4f %.4f %.4f %.4f (credit %.4f); restart %.4f %.4f %.4f %.4f %.4f (credit %.4f)\n",
               s.r, fh ? " fully hostile" : "", c[0], c[1], c[2], c[3], c[4], type_credit(c), d[0], d[1], d[2], d[3], d[4], type_credit(d));
        return 0;
    }
    if (!strcmp(argv[1], "typesall")) {
        /* typesall N MINRUNS: every stuck stack of N (top value 0) with at least MINRUNS runs: the distinct
         * vectors of expected glue types after mode 11's move, one example stack each */
        int n = atoi(argv[2]), R = atoi(argv[3]), m = n - 1, rest[MAXN], nv = 0;
        static St s;
        static double vec[200000][5];
        static int ex[200000][16];
        for (int i = 0; i < m; i++) rest[i] = i + 1;
        for (;;) {
            P[0] = 0;
            for (int i = 0; i < m; i++) P[i + 1] = rest[i];
            init_state(&s, P, n);
            int ks[2];
            if (s.r >= R && s.r > 1 && !merges(&s, ks)) {
                double c[5];
                m11_move_types(&s, c, 0);
                int f = -1;
                for (int v = 0; v < nv && f < 0; v++) {
                    int same = 1;
                    for (int t = 0; t < 5; t++) same &= fabs(vec[v][t] - c[t]) < 1e-9;
                    if (same) f = v;
                }
                if (f < 0 && nv < 200000) { memcpy(vec[nv], c, sizeof c); memcpy(ex[nv], P, n * sizeof(int)); nv++; }
            }
            int i = m - 2;
            while (i >= 0 && rest[i] > rest[i + 1]) i--;
            if (i < 0) break;
            int j = m - 1;
            while (rest[j] < rest[i]) j--;
            int t = rest[i]; rest[i] = rest[j]; rest[j] = t;
            for (int a2 = i + 1, b2 = m - 1; a2 < b2; a2++, b2--) { t = rest[a2]; rest[a2] = rest[b2]; rest[b2] = t; }
        }
        for (int v = 0; v < nv; v++) {
            printf("%.9f %.9f %.9f %.9f %.9f :", vec[v][0], vec[v][1], vec[v][2], vec[v][3], vec[v][4]);
            for (int i = 0; i < n; i++) printf(" %d", ex[v][i]);
            printf("\n");
        }
        return 0;
    }
    if (!strcmp(argv[1], "jstalls")) {
        /* jstalls SEEDS K v0 v1 ...: plays of mode 11 (seeds 1..SEEDS): the histogram of stalls per junction;
         * and, at every junction's appearance in the first play, the mean of its stalls over K plays
         * continued from there (its expected stalls given the history), largest values listed */
        int SE = atoi(argv[2]), K = atoi(argv[3]), n = read_ints(argc, argv, 4, P);
        static St s, c;
        static M11Move mv[2 * MAXN + 4];
        static int cnt[MAXN];
        long hist[16] = {0}, junctions = 0, stalls = 0;
        for (int sd = 1; sd <= SE; sd++) {
            init_state(&s, P, n);
            m11_rs = 0x9E3779B97F4A7C15ULL * (sd + 101);
            memset(cnt, 0, sizeof cnt);
            for (int t = 0; s.r > 1 && t < 4 * n; t++) {
                int m = m11_moves(&s, mv);
                if (mv[0].restart || mv[0].k2) { int e = stalled_junction(&s); if (e >= 0) cnt[e]++; }
                int j = m11_pick(mv, m), dh, dn, df;
                int kg = mv[j].k2 ? mv[j].k2 : (mv[j].restart ? 0 : mv[j].k1), jn = -1;
                if (kg) {
                    if (mv[j].k2) flip(&s, mv[j].k1);
                    if (glue_type(&s, kg) == 0) jn = edge_of(s.p[0], s.p[kg], n);
                    if (mv[j].k2) flip(&s, mv[j].k1);
                }
                m11_apply(&s, &mv[j], &dh, &dn, &df);
                if (jn >= 0) { junctions++; stalls += cnt[jn]; hist[cnt[jn] > 15 ? 15 : cnt[jn]]++; }
            }
        }
        printf("%ld junctions, %ld stalls (%.3f per junction); junctions by stalls:", junctions, stalls, (double)stalls / junctions);
        for (int i = 0; i < 16; i++) if (hist[i]) printf(" %d:%ld", i, hist[i]);
        printf("\n");
        /* conditional expectations at appearance, along the play with seed 1 */
        init_state(&s, P, n);
        m11_rs = 0x9E3779B97F4A7C15ULL * 102;
        double best = 0, sum = 0; long cntj = 0;
        static char isj[MAXN];
        for (int t = 0; s.r > 1 && t < 4 * n; t++) {
            for (int e = 0; e < n; e++) isj[e] = !edge_glued(&s, e) && gap_len(&s, e) == 1;
            int m = m11_moves(&s, mv), j = m11_pick(mv, m), dh, dn, df;
            m11_apply(&s, &mv[j], &dh, &dn, &df);
            for (int e = 0; e < n; e++) {
                if (isj[e] || edge_glued(&s, e) || gap_len(&s, e) != 1) continue;
                uint64_t save = m11_rs;
                double tot = 0;
                for (int k = 0; k < K; k++) { c = s; tot += junction_stalls_rollout(&c, e); }
                m11_rs = save;
                tot /= K; sum += tot; cntj++;
                if (tot > best) best = tot;
                if (tot > 1.0) printf("  junction %d-%d appearing at flip %d: expected stalls %.3f\n", e, (e + 1) % n, t + 1, tot);
            }
        }
        printf("along one play: %ld junctions appeared, mean expected stalls %.3f, largest %.3f\n", cntj, sum / cntj, best);
        return 0;
    }
    if (!strcmp(argv[1], "lemmab")) {
        /* lemmab N: every stack of N with top value 0 and a glue: does some glue worth -1 exist, does one
         * worth >= 0 exist then, and does mode 11's glue rule ever pick one worth -1 (section 26) */
        int n = atoi(argv[2]), m = n - 1, rest[MAXN];
        static St s;
        static M11Move mv[2 * MAXN + 4];
        long states = 0, minus = 0, rescued = 0, picked = 0;
        for (int i = 0; i < m; i++) rest[i] = i + 1;
        for (;;) {
            P[0] = 0;
            for (int i = 0; i < m; i++) P[i + 1] = rest[i];
            init_state(&s, P, n);
            int ks[2], c = merges(&s, ks);
            if (c) {
                states++;
                int lo = 9, hi = -9;
                for (int j = 0; j < c; j++) { int v = m11_glue_value(&s, ks[j]); if (v < lo) lo = v; if (v > hi) hi = v; }
                if (lo < 0) { minus++; rescued += hi >= 0; }
                int mm = m11_moves(&s, mv);
                for (int j = 0; j < mm; j++) picked += m11_glue_value(&s, mv[j].k1) < 0;
            }
            int i = m - 2;
            while (i >= 0 && rest[i] > rest[i + 1]) i--;
            if (i < 0) break;
            int j = m - 1;
            while (rest[j] < rest[i]) j--;
            int t = rest[i]; rest[i] = rest[j]; rest[j] = t;
            for (int a2 = i + 1, b2 = m - 1; a2 < b2; a2++, b2--) { t = rest[a2]; rest[a2] = rest[b2]; rest[b2] = t; }
        }
        printf("n=%d: %ld positions with a glue, %ld offer a glue worth -1, %ld of those also offer one worth >= 0; mode 11 picks one worth -1 at %ld\n",
               n, states, minus, rescued, picked);
        return 0;
    }
    if (!strcmp(argv[1], "escape")) {
        /* escape SEEDS K v0 v1 ...: along plays of mode 11 (seeds 1..SEEDS), at every fully hostile position
         * the chance (K continuations) that no further one follows; or, for a fully hostile stack given with
         * SEEDS = 0, its own chance */
        int SE = atoi(argv[2]), K = atoi(argv[3]), n = read_ints(argc, argv, 4, P);
        static St s;
        static M11Move mv[2 * MAXN + 4];
        if (SE == 0) {
            init_state(&s, P, n);
            m11_rs = 0x9E3779B97F4A7C15ULL * 977;
            int m = (s.r > 1) ? m11_moves(&s, mv) : 0;
            if (!m || !mv[0].restart) { printf("not fully hostile\n"); return 0; }
            printf("runs %d: escape chance %.4f (%d continuations)\n", s.r, m11_escape(&s, K), K);
            return 0;
        }
        long cnt = 0, plays_with = 0; double sum = 0, mn = 2; int mnr = 0;
        long hist[11] = {0};
        for (int sd = 1; sd <= SE; sd++) {
            init_state(&s, P, n);
            m11_rs = 0x9E3779B97F4A7C15ULL * (sd + 303);
            long before = cnt;
            for (int t = 0; s.r > 1 && t < 4 * n; t++) {
                int m = m11_moves(&s, mv);
                if (mv[0].restart) {
                    uint64_t save = m11_rs;
                    double e = m11_escape(&s, K);
                    m11_rs = save;
                    cnt++; sum += e; hist[(int)(e * 10)]++;
                    if (e < mn) { mn = e; mnr = s.r; }
                }
                int j = m11_pick(mv, m), dh, dn, df;
                m11_apply(&s, &mv[j], &dh, &dn, &df);
            }
            plays_with += cnt > before;
        }
        printf("%ld fully hostile positions in %d plays; escape chance mean %.3f, smallest %.3f (at %d runs); by tenths:", cnt, SE, cnt ? sum / cnt : 0, mn, mnr);
        for (int i = 0; i <= 10; i++) printf(" %ld", hist[i]);
        printf("\n");
        printf("identity of section 29: per play %.3f; chance of at least one %.3f divided by the mean escape chance %.3f\n",
               (double)cnt / SE, (double)plays_with / SE, cnt ? (double)plays_with / SE / (sum / cnt) : 0);
        return 0;
    }
    if (!strcmp(argv[1], "hardescape")) {
        /* hardescape N MINRUNS ITERS SEED K: hill climbing over fully hostile stacks of N with at least
         * MINRUNS runs for the smallest escape chance (K continuations with the same coins each time) */
        int n = atoi(argv[2]), R = atoi(argv[3]), K = atoi(argv[6]);
        long iters = atol(argv[4]);
        rs = 0x9E3779B97F4A7C15ULL * (uint64_t)(atol(argv[5]) + 1);
        static St s;
        static int cur[MAXN], Q[MAXN], best[MAXN];
        static M11Move mv[2 * MAXN + 4];
        double ce = 2, be = 2;
        long tries = 0;
        while (ce > 1.5) {
            for (int i = 0; i < n; i++) cur[i] = i;
            for (int i = n - 1; i > 0; i--) { int j = irand(i + 1); int t = cur[i]; cur[i] = cur[j]; cur[j] = t; }
            init_state(&s, cur, n);
            int ks[2];
            tries++;
            if (s.r >= R && !merges(&s, ks) && m11_moves(&s, mv) && mv[0].restart) { m11_rs = 4242; ce = m11_escape(&s, K); }
        }
        printf("start after %ld random stacks, escape %.4f\n", tries, ce);
        be = ce; memcpy(best, cur, n * sizeof(int));
        for (long it = 0; it < iters; it++) {
            memcpy(Q, cur, n * sizeof(int));
            int i = irand(n), j = irand(n - 1);
            if (j >= i) j++;
            if (i > j) { int t = i; i = j; j = t; }
            double u = urand();
            if (u < 0.4) { int t = Q[i]; Q[i] = Q[j]; Q[j] = t; }
            else if (u < 0.7) { for (int a = i, b = j; a < b; a++, b--) { int t = Q[a]; Q[a] = Q[b]; Q[b] = t; } }
            else { int x = Q[i]; memmove(Q + i, Q + i + 1, (j - i) * sizeof(int)); Q[j] = x; }
            init_state(&s, Q, n);
            int ks[2];
            if (s.r < R || merges(&s, ks) || !m11_moves(&s, mv) || !mv[0].restart) continue;
            m11_rs = 4242;
            double e = m11_escape(&s, K);
            if (e <= ce) {
                ce = e; memcpy(cur, Q, n * sizeof(int));
                if (e < be) { be = e; memcpy(best, Q, n * sizeof(int)); printf("it %ld escape %.4f runs %d\n", it, e, s.r); fflush(stdout); }
            }
        }
        printf("FINAL hardescape n=%d escape %.4f at", n, be);
        for (int i = 0; i < n; i++) printf(" %d", best[i]);
        printf("\n");
        return 0;
    }
    if (!strcmp(argv[1], "ksafe1")) {
        int K = atoi(argv[2]), depth = atoi(argv[3]);
        int n = read_ints(argc, argv, 4, P);
        static St s; init_state(&s, P, n);
        printf("K=%d depth=%d: %s (nodes %ld)\n", K, depth, ksafe2(&s, K, depth) ? "safe" : "NOT safe", ks_nodes);
        return 0;
    }
    if (!strcmp(argv[1], "ksplay")) {
        /* ksplay DMAX K SEEDS v0 v1 ...: the K-safe player (never-losing repairs of at most DMAX
         * flips, else a K-safe block): flips/n, losses/n, K-safe blocks, and positions found
         * not K-safe (none would mean the bound 1.5 n + n / K + 7 holds for these plays) */
        int dmax = atoi(argv[2]), K = atoi(argv[3]), S = atoi(argv[4]);
        int n = read_ints(argc, argv, 5, P);
        double tt = 0, loss = 0; long kb = 0, un = 0;
        for (int sd = 1; sd <= S; sd++) {
            KSStat q; ks_play(P, n, (uint64_t)sd, dmax, K, &q, NULL);
            tt += q.t; loss += q.loss; kb += q.kblocks; un += q.unsafe;
        }
        printf("n %d flips/n %.4f losses/n %.4f K-safe blocks %ld not K-safe %ld\n", n, tt / S / n, loss / S / n, kb, un);
        return 0;
    }
    if (!strcmp(argv[1], "kstape")) {
        int dmax = atoi(argv[2]), K = atoi(argv[3]);
        uint64_t seed = (uint64_t)atol(argv[4]);
        int n = read_ints(argc, argv, 5, P);
        static Tape tp; KSStat q;
        ks_play(P, n, seed, dmax, K, &q, &tp);
        printf("losses %ld kblocks %ld unsafe %ld cuts", q.loss, q.kblocks, q.unsafe);
        for (int i = 0; i < tp.len; i++) printf(" %d", tp.cut[i]);
        printf("\n");
        return 0;
    }
    if (!strcmp(argv[1], "nltape")) {
        /* nltape DMAX SEED v0 v1 ...: one play of the never-losing player: losses and cuts */
        int dmax = atoi(argv[2]);
        uint64_t seed = (uint64_t)atol(argv[3]);
        int n = read_ints(argc, argv, 4, P);
        static Tape tp;
        NLStat q; double psi;
        nl_play(P, n, seed, dmax, &q, &tp, &psi);
        printf("losses %ld longest %ld total %.0f cuts", q.loss, q.worst_d, psi);
        for (int i = 0; i < tp.len; i++) printf(" %d", tp.cut[i]);
        printf("\n");
        return 0;
    }
    if (!strcmp(argv[1], "nlplay")) {
        /* nlplay DMAX K v0 v1 ...: the never-losing player over seeds 1..K: flips/n, potential
         * losses, the longest repair needed, and the bound 2 (r_0 - 1) - Psi_start + losses + 6 */
        int dmax = atoi(argv[2]), K = atoi(argv[3]);
        int n = read_ints(argc, argv, 4, P);
        static St s0;
        init_state(&s0, P, n);
        double tt = 0, loss = 0, wst = 0; long wd = 0;
        for (int k = 1; k <= K; k++) {
            NLStat q; double psi;
            nl_play(P, n, (uint64_t)k, dmax, &q, NULL, &psi);
            tt += q.t; loss += q.loss; wst += q.waste; if (q.worst_d > wd) wd = q.worst_d;
        }
        printf("n %d flips/n %.4f waste/n %.4f losses/n %.4f longest repair %ld\n", n, tt / K / n, wst / K / n, loss / K / n, wd);
        if (getenv("NLHIST")) {
            printf("stuck positions by least D (all gaps odd):");
            for (int D = 1; D <= dmax + 1; D++) if (nl_dhist[D]) printf(" %d:%ld(%ld)", D, nl_dhist[D], nl_allodd[D]);
            printf("\n");
        }
        return 0;
    }
    if (!strcmp(argv[1], "exhaustsafe")) {
        /* exhaustsafe N DMAX: every stack of N with top value 0 (value rotation is a symmetry)
         * whose top run is stuck: the least D <= DMAX with a non-losing sequence of D flips */
        int n = atoi(argv[2]), dmax = atoi(argv[3]), m = n - 1, rest[MAXN];
        long hist[16] = {0}, shown = 0;
        static St s;
        for (int i = 0; i < m; i++) rest[i] = i + 1;
        for (;;) {
            P[0] = 0;
            for (int i = 0; i < m; i++) P[i + 1] = rest[i];
            init_state(&s, P, n);
            int ks[2];
            if (s.r > 1 && !merges(&s, ks)) {
                int D = 1, b = -100;
                for (; D <= dmax; D++) { b = best_dphi(&s, D, 0, -100); if (b >= 0) break; }
                hist[D]++;
                if (D > dmax && shown < 5) {
                    shown++;
                    printf("none within %d (best %d):", dmax, b);
                    for (int i = 0; i < n; i++) printf(" %d", P[i]);
                    printf("\n");
                }
            }
            int i = m - 2;
            while (i >= 0 && rest[i] > rest[i + 1]) i--;
            if (i < 0) break;
            int j = m - 1;
            while (rest[j] < rest[i]) j--;
            int t = rest[i]; rest[i] = rest[j]; rest[j] = t;
            for (int a = i + 1, b2 = m - 1; a < b2; a++, b2--) { t = rest[a]; rest[a] = rest[b2]; rest[b2] = t; }
        }
        printf("n=%d stuck stacks by the least D:", n);
        for (int D = 1; D <= dmax + 1; D++) printf(" %s%d:%ld", D > dmax ? ">" : "", D > dmax ? dmax : D, hist[D]);
        printf("\n");
        return 0;
    }
    if (!strcmp(argv[1], "showseq")) {
        /* showseq DMAX v0 v1 ...: the shortest non-losing sequence (if any within DMAX): each flip
         * with its value, the lifted run's old bottom value (the new top) and the glued pair */
        int dmax = atoi(argv[2]);
        int n = read_ints(argc, argv, 3, P);
        static St s; init_state(&s, P, n);
        int D;
        for (D = 1; D <= dmax; D++) { bs_best = -100; bs_len = 0; best_seq_rec(&s, D, 0, 0); if (bs_best >= 0) break; }
        if (D > dmax) { printf("none within %d\n", dmax); return 0; }
        printf("length %d total %d:\n", bs_len, bs_best);
        for (int i = 0; i < bs_len; i++) {
            int k = bs_seq[i], top = s.p[0], glue = k < n && tadj(s.p[0], s.p[k], n);
            if (glue) { int e = edge_of(s.p[0], s.p[k], n), gl = gap_len(&s, e);
                        printf("  glue %d onto %d (gap %d, value %+d)", top, s.p[k], gl, gl <= 2 ? 1 : (gl >= n ? 1 : 1 + dgpot(&s, e))); }
            else printf("  waste: cut %d (lifts the run ending with %d)", k, s.p[k - 1]);
            flip(&s, k);
            printf(" -> top %d\n", s.p[0]);
        }
        return 0;
    }
    if (!strcmp(argv[1], "bestseq")) {
        /* bestseq DMAX v0 v1 ...: the best total over sequences of D flips, for D = 1..DMAX */
        int dmax = atoi(argv[2]);
        int n = read_ints(argc, argv, 3, P);
        static St s;
        init_state(&s, P, n);
        for (int D = 1; D <= dmax; D++) printf("D=%d best %d\n", D, best_dphi(&s, D, 0, -100));
        return 0;
    }
    if (!strcmp(argv[1], "safescan")) {
        /* safescan N TRIALS DMAX SEED: random stacks, random never-break flips; for every
         * stuck position met, the least D <= DMAX with a sequence of D flips of total >= 0 */
        int n = atoi(argv[2]), trials = atoi(argv[3]), dmax = atoi(argv[4]);
        rs = 88172645463325252ULL ^ (uint64_t)atol(argv[5]);
        long hist[16] = {0}, worst_shown = 0;
        static St s;
        for (int tr = 0; tr < trials; tr++) {
            for (int i = 0; i < n; i++) P[i] = i;
            for (int i = n - 1; i > 0; i--) { int j = irand(i + 1), t = P[i]; P[i] = P[j]; P[j] = t; }
            init_state(&s, P, n);
            int steps = irand(3 * n);
            for (int st = 0; st < steps && s.r > 1; st++) {
                int ks[2];
                if (!merges(&s, ks)) {
                    int D = 1, b = -100;
                    for (; D <= dmax; D++) { b = best_dphi(&s, D, 0, -100); if (b >= 0) break; }
                    hist[D]++;
                    if (D > dmax && worst_shown < 3) {
                        worst_shown++;
                        printf("no non-losing sequence of <= %d flips (best %d):", dmax, b);
                        for (int i = 0; i < n; i++) printf(" %d", s.p[i]);
                        printf("\n");
                    }
                }
                /* a random never-break flip */
                int cand[MAXN], c = 0;
                for (int k = 2; k <= n; k++) if (k == n || s.brk[k]) cand[c++] = k;
                if (!c) break;
                flip(&s, cand[irand(c)]);
            }
        }
        printf("stuck positions by the least D with a non-losing sequence:");
        for (int D = 1; D <= dmax + 1; D++) printf(" %s%d:%ld", D > dmax ? ">" : "", D > dmax ? dmax : D, hist[D]);
        printf("\n");
        return 0;
    }
    if (!strcmp(argv[1], "costlyscan")) {
        /* costlyscan MODE K D v0 v1 ...: at every stuck position of modes 9 and 10 without a free
         * one-waste repair, the best total over sequences of at most D flips (histogram) */
        int mode = atoi(argv[2]), K = atoi(argv[3]);
        g_scan_depth = atoi(argv[4]);
        int n = read_ints(argc, argv, 5, P);
        for (int k = 1; k <= K; k++) { RepStat q; repair_play(P, n, (uint64_t)k, mode, &q, NULL); }
        printf("best total over <= %d flips at stuck positions without a free one-waste repair:", g_scan_depth);
        for (int i = 0; i < 16; i++) if (scan_hist[i]) printf(" %d:%d", i - 8, scan_hist[i]);
        printf("\n");
        return 0;
    }
    if (!strcmp(argv[1], "reptape")) {
        /* reptape MODE SEED v0 v1 ...: one play of the repair player: its counts and cuts */
        int mode = atoi(argv[2]);
        uint64_t seed = (uint64_t)atol(argv[3]);
        int n = read_ints(argc, argv, 4, P);
        static Tape tp;
        RepStat q;
        repair_play(P, n, seed, mode, &q, &tp);
        printf("good %ld bad %ld waste %ld uncharged %ld psi_loss %ld cuts", q.good, q.bad, q.waste,
               q.lgv_good, q.psi_loss);
        for (int i = 0; i < tp.len; i++) printf(" %d", tp.cut[i]);
        printf("\n");
        return 0;
    }
    if (!strcmp(argv[1], "repstat")) {
        /* repstat MODE K v0 v1 ...: the repair player's counts per n, mean over seeds 1..K */
        int mode = atoi(argv[2]), K = atoi(argv[3]);
        int n = read_ints(argc, argv, 4, P);
        static St s0;
        init_state(&s0, P, n);
        double g = 0, b = 0, l = 0, w = 0, t = 0, ll = 0, lo = 0, ps = 0, pn = 0, pt = 0, sm = 0, bs = 0, rr = 0, ls = 0, sf = 0, rp = 0, ra = 0;
        int off = getenv("SEEDOFF") ? atoi(getenv("SEEDOFF")) : 0;   /* fresh seeds: SEEDOFF=1000 */
        for (int k = 1; k <= K; k++) {
            RepStat q;
            repair_play(P, n, (uint64_t)(k + off), mode, &q, NULL);
            g += q.good; b += q.bad; l += q.lgv_good; w += q.waste; t += q.t; ll += q.ll;
            lo += q.lgv_odd; ps += q.psi_loss; pn += q.pnat; pt += q.pst; sm += q.sum; bs += q.badsplit; rr += q.restarts; ls += q.lone_stall; sf += q.stall_first; rp += q.repay; ra += q.repaid_any;
        }
        double d = (double)K * n;
        printf("r0/n %.3f good %.3f bad %.3f lgv_good %.3f waste %.3f lone-lone %.3f flips %.3f "
               "bound %.3f (18/11 = 1.636) lgv_odd %.4f psi_loss %.4f\n", s0.r / (double)n, g / d, b / d, l / d, w / d, ll / d,
               t / d, (2.0 * (s0.r - 1) - (g - l) / K + 6) / n, lo / d, ps / d);
        printf("junction presentations after glues: natural %.4f stalled %.4f; glues worth -1 %.4f; step total %.4f (per n)\n",
               pn / d, pt / d, bs / d, sm / d);
        printf("Theorem C'': wasted flips %.4f, repaid by their next glue %.4f, natural presentations %.4f, glues worth -1 %.4f: W - R - N + B = %.4f (per n); allowance %.4f\n",
               w / d, ra / d, pn / d, bs / d, (w - ra - pn + bs) / d, 18.0 / 11 - start_cost(P, n) / n);
        if (mode >= 11) printf("random restarts %.4f per n (at single values %.4f; stalls at the first glue after a restart %.4f; restarts repaid by the next glue %.4f)\n", rr / d, ls / d, sf / d, rp / d);
        return 0;
    }
    if (!strcmp(argv[1], "profile")) {
        /* profile PLAYER K v0 v1 ...: over K seeds (rgr_ players) or once, the mean number of
         * wasted flips after each tenth of the gluing flips, and the best (glues - waste) */
        int K = atoi(argv[3]);
        int n = read_ints(argc, argv, 4, P);
        double waste[11] = {0}, best = 0;
        for (int k = 1; k <= K; k++) {
            char who[64];
            if (!strcmp(argv[2], "rgr") || !strcmp(argv[2], "rgt") || !strcmp(argv[2], "rgs")) snprintf(who, sizeof who, "%s_%d", argv[2], k); else snprintf(who, sizeof who, "%s", argv[2]);
            static St s; static Tape tp;
            play2(who, P, n, &tp);
            init_state(&s, P, n);
            int m = 0, idle = 0, mark = 1, bnet = 0, r0 = s.r;
            for (int i = 0; i < tp.len; i++) {
                int r = s.r;
                flip(&s, tp.cut[i]);
                if (s.r < r) m += r - s.r; else idle += 1 + (s.r - r);
                while (mark <= 10 && m >= (r0 - 1) * mark / 10) { waste[mark] += idle; mark++; }
                if (m - idle > bnet) bnet = m - idle;
            }
            best += bnet;
        }
        if (g_forced_trap) printf("forced trap glues per play %.2f; ", (double)g_forced_trap / K);
        printf("glues total %d; mean wasted flips after each tenth of the glues:", n - 1);
        for (int i = 1; i <= 10; i++) printf(" %.1f", waste[i] / K);
        printf("; best glues-waste %.1f (%.3f n)\n", best / K, best / K / n);
        return 0;
    }
    if (!strcmp(argv[1], "exhaust")) {
        /* exhaust PLAYER N: every stack of N pancakes with top value 0 (the players
         * are invariant under rotating the values, a symmetry of the run game);
         * histogram of min_t (t + 2 r_t) - ceil(3N/2) and a worst stack */
        int n = atoi(argv[3]), m = n - 1, rest[MAXN], worst = -1000000, W[MAXN];
        static long hist[512];
        for (int i = 0; i < m; i++) rest[i] = i + 1;
        for (;;) {
            P[0] = 0;
            for (int i = 0; i < m; i++) P[i + 1] = rest[i];
            int sc = play2(argv[2], P, n, NULL) / 2 - (3 * n + 1) / 2;
            hist[sc + 256]++;
            if (sc > worst) { worst = sc; memcpy(W, P, n * sizeof(int)); }
            int i = m - 2;
            while (i >= 0 && rest[i] > rest[i + 1]) i--;
            if (i < 0) break;
            int j = m - 1;
            while (rest[j] < rest[i]) j--;
            int t = rest[i]; rest[i] = rest[j]; rest[j] = t;
            for (int l = i + 1, r = m - 1; l < r; l++, r--) { t = rest[l]; rest[l] = rest[r]; rest[r] = t; }
        }
        printf("exhaust %s n=%d max score-ceil(3n/2) %d at ", argv[2], n, worst);
        print_stack(W, n);
        printf("histogram");
        for (int i = 0; i < 512; i++) if (hist[i]) printf(" %d:%ld", i - 256, hist[i]);
        printf("\n");
        return 0;
    }
    if (!strcmp(argv[1], "grow")) {
        int target = atoi(argv[3]), tries = atoi(argv[4]), polish = atoi(argv[5]);
        rs = 0x9E3779B97F4A7C15ULL * (uint64_t)(atol(argv[6]) + 1);
        for (int i = 0; i < 10; i++) rnd();
        int m = read_ints(argc, argv, 7, P);
        grow(argv[2], P, m, target, tries, polish);
        return 0;
    }
    if (!strcmp(argv[1], "anneal")) {
        int n = atoi(argv[3]);
        long iters = atol(argv[4]);
        rs = 0x9E3779B97F4A7C15ULL * (uint64_t)(atol(argv[5]) + 1);
        for (int i = 0; i < 10; i++) rnd();
        anneal(argv[2], n, iters);
        return 0;
    }
    fprintf(stderr, "unknown mode %s\n", argv[1]);
    return 2;
}
