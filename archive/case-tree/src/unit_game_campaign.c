/*
 * Fast unit game (full merge rule) and its explicit players, for large
 * adversarial searches. See notebook/half-free-tops.md and
 * notebook/unit-game-campaign.md.
 *
 * With the full merge rule the unit configuration is exactly Hunter's
 * decomposition of the current stack: blocks are maximal stack segments of
 * target-adjacent values whose partners are adjacent, every other value is a
 * free unit. A move reverses a prefix that ends at a unit boundary.
 *
 * Players (each mirrors the Python reference move for move):
 *   attach  src/attach_strategy.py, play
 *   attach2 src/attach_strategy.py, play(chooser=choose2)
 *   attach3 src/attach_strategy.py, play(chooser=choose3)
 *   look    src/attach_strategy.py, play(chooser=choose_look)
 *   look8   src/attach_strategy.py, play(chooser=choose_look8)   (lookH<k>: horizon k)
 *   hyb8    src/attach_strategy.py, play(chooser=choose_hyb8)
 *   lookD1..lookD3  src/attach_strategy.py, look_variant(1..3) (experiments; never attach)
 *   phi     src/probe_unit_game.py, phi_play
 *   disc    src/probe_unit_game.py, phi_play(disciplined=True)
 *   port    the minimum debt of attach, phi and disc
 *   ends8   look8, but at a deep stuck top it first flips the whole stack when the new top is not stuck
 *   rand3_S rand3 with seed S (random debt-free moves at block tops); ravgK/rminK/rattK over K seeds;
 *           park:P the same, parking the top block on the block it faces instead of attaching
 *   batch8  look8, but at a deep stuck top it merges the chain of blocks facing away
 *           (batchH<k>: horizon k); notebook/two-pairings.md, section 4
 *   alt:P   P under the second partner matching (2i+1, 2i+2), played on the stack
 *           with every value increased by one, reported as nu(P+1) + debt - nu(P)
 *   dual:P  the better of P and alt:P;  sum:P  their sum (callers subtracting B0 get each minus B0)
 *   pen:P   P minus 3 per unit that alt:P is below B0 (hard for one, quiet for the other)
 *
 * Usage:
 *   unit_game_campaign validate                 read stacks on stdin, print debts and words
 *   unit_game_campaign play PLAYER v0 v1 ...    debt of one stack
 *   unit_game_campaign anneal PLAYER N ITERS SEED [v0 v1 ...]
 *   unit_game_campaign compose PLAYER K v0 v1 ...   debts of 1..K glued copies
 *   unit_game_campaign bench PLAYER N COUNT SEED
 *   unit_game_campaign late PLAYER K M BL ITERS SEED   K blocks of BL values, M free pairs
 *   unit_game_campaign stuckscan H NB                  short continuations at attach3's attach moves
 *   unit_game_campaign exhaust PLAYER N [FIRST]        worst case over all stacks of N pancakes
 *   unit_game_campaign optimal N [FILE]                best possible play on every stack, N <= 10 (FILE: values by rank)
 *   unit_game_campaign joint PLAYER N                  joint histogram of PLAYER's debts under both matchings
 *   unit_game_campaign tape BATCHH|ENDSH v0 v1 ...     batch or end-switching player: debt, batches or switches, links, cuts
 *   GROW_SYM=1 unit_game_campaign grow ...             insert two consecutive values anywhere on the cycle
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAXN 1024
#define MAXW 16

typedef struct {
    int n;
    int p[MAXN];
    int pos[MAXN];
    int inside[MAXN];
    int L;
    int ustart[MAXN + 1];
    int ukind[MAXN];   /* 0 free, 1 block */
    int uof[MAXN];     /* unit index of a position */
    int nfree, nblock, nu, A, phi;
} St;

static int stamp_arr[MAXN];
static int stamp_now = 1;

static inline int tadj(int a, int b, int n) {
    int d = a - b;
    if (d < 0) d = -d;
    return d == 1 || d == n - 1;
}

static void decompose(St *s) {
    int n = s->n, *p = s->p;
    for (int i = 0; i < n; i++) {
        int v = p[i] ^ 1;
        s->inside[i] = (i > 0 && p[i - 1] == v) || (i < n - 1 && p[i + 1] == v);
    }
    int L = 0, nf = 0, nb = 0;
    int i = 0;
    while (i < n) {
        s->ustart[L] = i;
        if (s->inside[i]) {
            int j = i + 1;
            while (j < n && s->inside[j] && tadj(p[j - 1], p[j], n)) j++;
            s->ukind[L] = 1;
            for (int k = i; k < j; k++) s->uof[k] = L;
            nb++;
            i = j;
        } else {
            s->ukind[L] = 0;
            s->uof[i] = L;
            nf++;
            i++;
        }
        L++;
    }
    s->ustart[L] = n;
    s->L = L;
    s->nfree = nf;
    s->nblock = nb;
    s->nu = 3 * nf / 2 + 2 * nb;
    stamp_now++;
    int A = 0;
    for (int k = 0; k < n; k++) {
        if (s->inside[k]) continue;
        int q = p[k];
        int att = (k > 0 && s->inside[k - 1] && tadj(p[k - 1], q, n)) ||
                  (k < n - 1 && s->inside[k + 1] && tadj(p[k + 1], q, n));
        if (att && stamp_arr[q >> 1] != stamp_now) {
            stamp_arr[q >> 1] = stamp_now;
            A++;
        }
    }
    s->A = A;
    s->phi = s->nu - 2 * A;
}

static void flip_len(St *s, int len) {
    int *p = s->p;
    for (int i = 0, j = len - 1; i < j; i++, j--) {
        int t = p[i]; p[i] = p[j]; p[j] = t;
    }
    for (int i = 0; i < len; i++) s->pos[p[i]] = i;
}

static void flip_units(St *s, int k) {
    flip_len(s, s->ustart[k]);
    decompose(s);
}

static void init_state(St *s, const int *P, int n) {
    s->n = n;
    memcpy(s->p, P, n * sizeof(int));
    for (int i = 0; i < n; i++) s->pos[P[i]] = i;
    decompose(s);
}

static inline int unit_of(const St *s, int v) { return s->uof[s->pos[v]]; }
static inline int utop(const St *s, int u) { return s->p[s->ustart[u]]; }
static inline int ubot(const St *s, int u) { return s->p[s->ustart[u + 1] - 1]; }

/* target neighbour of end value e of unit u lying outside u, or -1 */
static int outer(const St *s, int u, int e) {
    int n = s->n;
    int c1 = (e + 1) % n, c2 = (e - 1 + n) % n;
    if (unit_of(s, c1) != u) return c1;
    if (unit_of(s, c2) != u) return c2;
    return -1;
}

enum { K_FREE, K_TOP, K_BOTTOM, K_MID };
static int end_kind(const St *s, int v) {
    int u = unit_of(s, v);
    if (s->ukind[u] == 0) return K_FREE;
    if (utop(s, u) == v) return K_TOP;
    if (ubot(s, u) == v) return K_BOTTOM;
    return K_MID;
}

/* ---------- words: instructions evaluated on the current state ---------- */
typedef struct { int v, off; } Ins;    /* k = (v < 0 ? off : unit_of(v) + off) */
typedef struct { int len; Ins ins[MAXW]; } Word;

static Word w1(int v, int o) { Word w; w.len = 1; w.ins[0].v = v; w.ins[0].off = o; return w; }
static Word w2(int v1, int o1, int v2, int o2) {
    Word w = w1(v1, o1); w.len = 2; w.ins[1].v = v2; w.ins[1].off = o2; return w;
}
static Word w3(int v1, int o1, int v2, int o2, int v3, int o3) {
    Word w = w2(v1, o1, v2, o2); w.len = 3; w.ins[2].v = v3; w.ins[2].off = o3; return w;
}

typedef struct { int len; int cut[8 * MAXN]; } Tape;

static void apply_word(St *s, const Word *w, Tape *tape) {
    for (int i = 0; i < w->len; i++) {
        int k = w->ins[i].v < 0 ? w->ins[i].off : unit_of(s, w->ins[i].v) + w->ins[i].off;
        if (k < 1 || k > s->L) { fprintf(stderr, "bad cut %d of %d\n", k, s->L); exit(3); }
        if (tape) tape->cut[tape->len++] = s->ustart[k];
        flip_units(s, k);
    }
}

/* attachments: (unit of q, unit of K), in the order of the Python reference */
static int attachments(const St *s, int *qi, int *ki) {
    int c = 0, n = s->n;
    for (int i = 0; i < s->L; i++) {
        if (s->ukind[i]) continue;
        int q = utop(s, i);
        if (i > 0 && s->ukind[i - 1] && tadj(ubot(s, i - 1), q, n)) { qi[c] = i; ki[c] = i - 1; c++; }
        if (i + 1 < s->L && s->ukind[i + 1] && tadj(utop(s, i + 1), q, n)) { qi[c] = i; ki[c] = i + 1; c++; }
    }
    return c;
}

static Word cash_word(const St *s, int qi, int ki) {
    int q = utop(s, qi), r = q ^ 1;
    int ri = unit_of(s, r);
    if (ki < qi) return w2(q, 1, r, 0);
    if (ri < qi) return w2(r, 1, q, 0);
    return w3(q, 2, q, 1, r, 0);
}

static Word c2_word(const St *s) {
    int J0 = utop(s, 0);
    int q = outer(s, 0, J0), r = q ^ 1;
    if (unit_of(s, r) > unit_of(s, q)) return w3(q, 0, r, 1, q, 0);
    return w3(q, 0, q, 1, r, 0);
}

/* first well-oriented pair (Python order), returns 0 if none */
static int first_well_oriented(const St *s, Word *out) {
    int n = s->n;
    for (int a = 0; a < s->L; a++) {
        if (!s->ukind[a]) continue;
        for (int b = a + 1; b < s->L; b++) {
            if (!s->ukind[b]) continue;
            int sa = s->ustart[a + 1] - s->ustart[a], sb = s->ustart[b + 1] - s->ustart[b];
            if (sa + sb == n) continue;
            int xa = utop(s, a), xb = ubot(s, a), wt = utop(s, b), wb = ubot(s, b);
            if (tadj(xb, wb, n)) { *out = w2(wt, 1, xa, 0); return 1; }
            if (tadj(xb, wt, n)) { *out = w2(xa, 1, wt, 0); return 1; }
        }
    }
    return 0;
}

/* ---------------- attach player ---------------- */
static long g_attach_moves = 0;   /* attach moves made by attach_choose */
static Word attach_choose(const St *s) {
    if (!s->ukind[0]) {
        int t = utop(s, 0), pv = t ^ 1, pi = unit_of(s, pv);
        static int qi[MAXN], ki[MAXN];
        int c = attachments(s, qi, ki);
        for (int i = 0; i < c; i++)
            if (qi[i] == pi && ki[i] < qi[i]) return cash_word(s, qi[i], ki[i]);
        return w1(pv, 0);
    }
    int J0 = utop(s, 0), J1 = ubot(s, 0);
    int q = outer(s, 0, J0), qs = outer(s, 0, J1);
    if (q >= 0 && end_kind(s, q) == K_TOP) return w1(q, 0);
    if (qs >= 0 && end_kind(s, qs) == K_TOP) return w2(-1, 1, qs, 0);
    if (qs >= 0 && end_kind(s, qs) == K_BOTTOM) return w2(qs, 1, J0, 0);
    if (q >= 0 && end_kind(s, q) == K_FREE) return c2_word(s);
    Word w;
    if (first_well_oriented(s, &w)) return w;
    static int qi[MAXN], ki[MAXN];
    int c = attachments(s, qi, ki);
    if (c) {
        Word best = cash_word(s, qi[0], ki[0]);
        for (int i = 1; i < c; i++) {
            Word x = cash_word(s, qi[i], ki[i]);
            if (x.len < best.len) best = x;
        }
        return best;
    }
    g_attach_moves++;
    return w2(qs, 1, J0, 0);
}

/* attach2: the attach player, but it never lets C2 consume a value whose
 * partner is attached elsewhere (it cashes that attachment instead), and at a
 * top whose bottom-side exterior is attached directly below it, it cashes. */
static Word attach2_choose(const St *s) {
    static int qi[MAXN], ki[MAXN];
    if (!s->ukind[0]) return attach_choose(s);
    int J0 = utop(s, 0), J1 = ubot(s, 0);
    int q = outer(s, 0, J0), qs = outer(s, 0, J1);
    if (q >= 0 && end_kind(s, q) == K_TOP) return w1(q, 0);
    if (qs >= 0 && end_kind(s, qs) == K_TOP) return w2(-1, 1, qs, 0);
    if (qs >= 0 && end_kind(s, qs) == K_BOTTOM) return w2(qs, 1, J0, 0);
    int c = attachments(s, qi, ki);
    if (q >= 0 && end_kind(s, q) == K_FREE) {
        int r = q ^ 1, ri = unit_of(s, r);
        for (int i = 0; i < c; i++)
            if (qi[i] == ri) return cash_word(s, qi[i], ki[i]);   /* keep r's attachment */
        return c2_word(s);
    }
    Word w;
    if (first_well_oriented(s, &w)) return w;
    if (qs >= 0 && s->L > 1 && !s->ukind[1] && utop(s, 1) == qs) return w2(-1, 2, qs ^ 1, 0);
    if (qs >= 0) {
        int r = qs ^ 1, ri = unit_of(s, r);
        for (int i = 0; i < c; i++)
            if (qi[i] == ri) return cash_word(s, qi[i], ki[i]);   /* credited pair: cash it */
    }
    if (c) {
        Word best = cash_word(s, qi[0], ki[0]);
        for (int i = 1; i < c; i++) {
            Word x = cash_word(s, qi[i], ki[i]);
            if (x.len < best.len) best = x;
        }
        return best;
    }
    return w2(qs, 1, J0, 0);
}

/* attach3: attach2, but the attach move picks its orientation so that the
 * attachment can always be cashed in two moves: q above its block when q's
 * partner lies above q (P q* rev(J) C), otherwise the block above q
 * (rev(P) J q* C, flip J then reverse down to q). */
static Word attach3_choose(const St *s) {
    Word w = attach2_choose(s);
    if (!s->ukind[0] || w.len != 2 || w.ins[1].v != utop(s, 0)) return w;
    int J1 = ubot(s, 0), qs = outer(s, 0, J1);
    if (qs < 0 || end_kind(s, qs) != K_FREE || w.ins[0].v != qs || w.ins[0].off != 1) return w;
    if (unit_of(s, qs ^ 1) < unit_of(s, qs)) return w;
    return w2(-1, 1, qs, 0);
}
/* rand3: attach3, except that at a block top without a one-flip join it picks
 * uniformly at random among all moves of debt at most 0 (flip the block then
 * join, the two-flip join on its bottom side, C2, every well-oriented block pair
 * anywhere, every attachment cash), attaching only when there is none. The
 * point is to take control of the parity that decides, at each later block
 * top, whether a one-flip join is available (notebook/two-pairings.md). */
static uint64_t prs = 1;
static int rand_park = 0;           /* at a stuck top facing a bottom end, flip the top block onto it (+1) instead of attaching */
static inline uint64_t prnd(void) { prs ^= prs << 13; prs ^= prs >> 7; prs ^= prs << 17; return prs; }
static long g_rs_tt, g_rs_tb, g_rs_tb_free, g_rs_attach, g_rs_free;
static Word rand3_choose(const St *s) {
    if (!s->ukind[0]) return attach3_choose(s);
    int n = s->n, J0 = utop(s, 0), J1 = ubot(s, 0);
    int q = outer(s, 0, J0), qs = outer(s, 0, J1);
    if (q >= 0 && end_kind(s, q) == K_TOP) { g_rs_tt++; return w1(q, 0); }
    if (q >= 0 && end_kind(s, q) == K_BOTTOM) { g_rs_tb++; if (qs >= 0 && end_kind(s, qs) == K_FREE) g_rs_tb_free++; }
    if (q >= 0 && end_kind(s, q) == K_FREE) g_rs_free++;
    static Word opt[4 * MAXN];
    int c = 0;
    if (qs >= 0 && end_kind(s, qs) == K_TOP) opt[c++] = w2(-1, 1, qs, 0);
    if (qs >= 0 && end_kind(s, qs) == K_BOTTOM) opt[c++] = w2(qs, 1, J0, 0);
    if (q >= 0 && end_kind(s, q) == K_FREE) opt[c++] = c2_word(s);
    for (int a = 0; a < s->L && c < 4 * MAXN - 2; a++) {
        if (!s->ukind[a]) continue;
        for (int b = a + 1; b < s->L; b++) {
            if (!s->ukind[b]) continue;
            int sa = s->ustart[a + 1] - s->ustart[a], sb = s->ustart[b + 1] - s->ustart[b];
            if (sa + sb == n) continue;
            int xa = utop(s, a), xb = ubot(s, a), wt = utop(s, b), wb = ubot(s, b);
            if (tadj(xb, wb, n)) opt[c++] = w2(wt, 1, xa, 0);
            else if (tadj(xb, wt, n)) opt[c++] = w2(xa, 1, wt, 0);
        }
    }
    static int qi[MAXN], ki[MAXN];
    int m = attachments(s, qi, ki);
    for (int i = 0; i < m && c < 4 * MAXN; i++) opt[c++] = cash_word(s, qi[i], ki[i]);
    if (c) return opt[prnd() % (uint64_t)c];
    g_rs_attach++;
    if (rand_park && q >= 0 && end_kind(s, q) == K_BOTTOM) return w1(q, 0);   /* park J on Y: a durable BB pair */
    return attach3_choose(s);
}
static int play_rand3(const int *P, int n, uint64_t seed, Tape *tape) {
    static St s;
    static Tape local;
    init_state(&s, P, n);
    prs = 0x9E3779B97F4A7C15ULL * (seed + 1);
    for (int i = 0; i < 8; i++) prnd();
    int nu0 = s.nu;
    if (!tape) tape = &local;
    tape->len = 0;
    for (int guard = 0; s.nfree; guard++) {
        if (guard >= 20 * n) { fprintf(stderr, "rand3 player did not finish\n"); exit(4); }
        Word w = rand3_choose(&s);
        apply_word(&s, &w, tape);
    }
    return tape->len - (nu0 - 2 * s.nblock);
}
static int play_attach3(const int *P, int n, Tape *tape) {
    static St s;
    static Tape local;
    init_state(&s, P, n);
    int nu0 = s.nu;
    if (!tape) tape = &local;
    tape->len = 0;
    for (int guard = 0; s.nfree; guard++) {
        if (guard >= 20 * n) { fprintf(stderr, "attach3 player did not finish\n"); exit(4); }
        Word w = attach3_choose(&s);
        apply_word(&s, &w, tape);
    }
    return tape->len - (nu0 - 2 * s.nblock);
}

/* ---------------- short continuations and the look player ----------------
 * A flip creates exactly one new adjacency, at its cut, so it lowers nu only
 * if the old top unit bonds with the unit below the cut. Hence every state
 * has at most one *bonding* cut: the partner of a free top (C1), or the block
 * whose top value is the exterior of the top block's top value (C3). All
 * other cuts have drop 0. short_search enumerates sequences of at most H
 * flips with at most NB non-bonding flips, and keeps the one of least debt
 * (flips minus drop) among those that lower nu, preferring shorter ones and
 * then larger drops; the first found wins ties. Order: the bonding cut first,
 * then non-bonding cuts 1..L. */
static int bond_cut(const St *s) {
    if (!s->ukind[0]) return unit_of(s, utop(s, 0) ^ 1);
    int q = outer(s, 0, utop(s, 0));
    if (q >= 0 && end_kind(s, q) == K_TOP) return unit_of(s, q);
    return -1;
}
static int ss_best_debt, ss_best_len, ss_best_drop, ss_seq[MAXW], ss_cur[MAXW];
static char ss_best_pat[MAXW + 1], ss_cur_pat[MAXW + 1];
static unsigned ss_patmask;           /* scan mode: bit per pattern found (see ss_pat_index) */
static int ss_scan = 0;
static int ss_limit = 0;            /* largest debt accepted */
static int ss_pat_index(int len) {   /* patterns as binary strings with a leading 1 */
    int x = 1;
    for (int i = 0; i < len; i++) x = 2 * x + (ss_cur_pat[i] == 'b');
    return x;
}
static void ss_try(St *s, int k, int bonding, int depth, int H, int nb_left, int debt, int drop);
static void ss_dfs(St *s, int depth, int H, int nb_left, int debt, int drop) {
    int kb = bond_cut(s);
    if (kb >= 1) ss_try(s, kb, 1, depth, H, nb_left, debt, drop);
    if (nb_left == 0 || depth + 1 >= H) return;
    for (int k = 1; k <= s->L; k++)
        if (k != kb) ss_try(s, k, 0, depth, H, nb_left - 1, debt, drop);
}
static void ss_try(St *s, int k, int bonding, int depth, int H, int nb_left, int debt, int drop) {
    int cut = s->ustart[k], nb = s->nu;
    flip_units(s, k);
    int d = nb - s->nu, nd = debt + 1 - d, ndrop = drop + d;
    ss_cur[depth] = k;
    ss_cur_pat[depth] = bonding ? 'b' : 'n';
    if (ndrop >= 1 && nd <= ss_limit) {
        if (ss_scan) ss_patmask |= 1u << ss_pat_index(depth + 1);
        if (nd < ss_best_debt || (nd == ss_best_debt && (depth + 1 < ss_best_len ||
                                  (depth + 1 == ss_best_len && ndrop > ss_best_drop)))) {
            ss_best_debt = nd; ss_best_len = depth + 1; ss_best_drop = ndrop;
            memcpy(ss_seq, ss_cur, sizeof ss_cur);
            memcpy(ss_best_pat, ss_cur_pat, depth + 1); ss_best_pat[depth + 1] = 0;
        }
    }
    if (depth + 1 < H && s->nfree && nd - 4 * (H - depth - 1) <= ss_limit)
        ss_dfs(s, depth + 1, H, nb_left, nd, ndrop);
    flip_len(s, cut);
    decompose(s);
}
/* least-debt non-losing continuation from s; returns its length (0 if none) */
static int short_search(const St *s, int H, int NB) {
    static St t;
    t = *s;
    ss_best_debt = ss_limit + 1; ss_best_len = 99; ss_best_drop = 0; ss_patmask = 0; ss_best_pat[0] = 0;
    ss_dfs(&t, 0, H, NB, 0, 0);
    return ss_best_debt <= ss_limit ? ss_best_len : 0;
}

/* attach2/attach3 attach words (either orientation) */
static int is_attach_word(const St *s, const Word *w) {
    if (!s->ukind[0] || w->len != 2) return 0;
    int J0 = utop(s, 0), qs = outer(s, 0, ubot(s, 0));
    if (qs < 0 || end_kind(s, qs) != K_FREE) return 0;
    if (w->ins[0].v == qs && w->ins[0].off == 1 && w->ins[1].v == J0 && w->ins[1].off == 0) return 1;
    return w->ins[0].v == -1 && w->ins[0].off == 1 && w->ins[1].v == qs && w->ins[1].off == 0;
}

/* batch: merge the chain of blocks facing away from each other that starts at
 * the top block. A0 is the top block; A(i+1) is the block whose bottom value
 * is the exterior of A(i)'s top value, as long as it lies below A(i). With X(i)
 * the units between A(i-1) and A(i), the 2r+1 chunk flips
 *     (2r-1, 2r+1, 2r), then (2r+1-j, 2r-1-j) for j = 0..r-2     ((1,3,2) if r = 1)
 * turn A0 X1 A1 ... Xr Ar into Xr Ar A(r-1) ... A0 X1 ... X(r-1), every block in
 * its original orientation, so the chain is one block: 2r+1 flips for r joins.
 * The flips are applied as cut lengths; if a cut ever falls inside a unit
 * (a bonus bond made a unit straddle a chunk boundary) the rest is dropped. */
static long g_batch_moves = 0, g_batch_links = 0;
static int batch_chain(const St *s, int *a) {
    int r = 0;
    a[0] = 0;
    int q = outer(s, 0, utop(s, 0));
    if (q < 0 || end_kind(s, q) != K_BOTTOM) return 0;
    a[++r] = unit_of(s, q);
    for (;;) {
        int e = outer(s, a[r], utop(s, a[r]));
        if (e < 0 || end_kind(s, e) != K_BOTTOM || unit_of(s, e) <= a[r]) break;
        a[r + 1] = unit_of(s, e);
        r++;
    }
    return r;
}
static void apply_batch(St *s, Tape *tape) {
    static int a[MAXN], sz[2 * MAXN + 1], ord[2 * MAXN + 1], ks[2 * MAXN + 1];
    int r = batch_chain(s, a);
    if (r < 1) { fprintf(stderr, "batch without a chain\n"); exit(3); }
    g_batch_moves++; g_batch_links += r;
    sz[0] = s->ustart[1];
    for (int i = 1; i <= r; i++) {
        sz[2 * i - 1] = s->ustart[a[i]] - s->ustart[a[i - 1] + 1];
        sz[2 * i] = s->ustart[a[i] + 1] - s->ustart[a[i]];
    }
    int m = 2 * r + 1, nk = 0;
    for (int i = 0; i < m; i++) ord[i] = i;
    if (r == 1) { ks[0] = 1; ks[1] = 3; ks[2] = 2; nk = 3; }
    else {
        ks[nk++] = 2 * r - 1; ks[nk++] = 2 * r + 1; ks[nk++] = 2 * r;
        for (int j = 0; j <= r - 2; j++) { ks[nk++] = 2 * r + 1 - j; ks[nk++] = 2 * r - 1 - j; }
    }
    for (int t = 0; t < nk; t++) {
        int k = ks[t], len = 0;
        for (int i = 0; i < k; i++) len += sz[ord[i]];
        int ok = 0;
        for (int u = 1; u <= s->L; u++) if (s->ustart[u] == len) { ok = 1; break; }
        if (!ok) return;
        for (int i = 0, j = k - 1; i < j; i++, j--) { int x = ord[i]; ord[i] = ord[j]; ord[j] = x; }
        if (tape) tape->cut[tape->len++] = len;
        flip_len(s, len);
        decompose(s);
        if (!s->nfree) return;
    }
}

/* look: attach3, except that where attach3 would attach it plays the
 * least-debt non-losing continuation of at most look_H flips, of which only
 * the first may be non-bonding (look_NB = 1), if one exists. Allowing two
 * non-bonding flips changed little on the grown stacks and costs a factor of
 * about fifty in time. */
static int look_H = 4, look_NB = 1;
static int look_deep = 0;
static int look_switch = 0;         /* at a deep stuck top, flip the whole stack first when the other end is not stuck */
static long g_switches = 0;           /* at a deep stuck top: 0 attach, 1 join J and W, 2 debt-1 search, 3 flip J and C2 */
static long g_look_found = 0, g_look_attach = 0;
static Word look_choose(const St *s) {
    Word w = attach3_choose(s);
    if (!is_attach_word(s, &w)) return w;
    if (short_search(s, look_H, look_NB)) {
        Word x; x.len = ss_best_len;
        for (int i = 0; i < ss_best_len; i++) { x.ins[i].v = -1; x.ins[i].off = ss_seq[i]; }
        g_look_found++;
        return x;
    }
    g_look_attach++;
    if (look_switch) {                    /* switch ends: flip the whole stack if the new top is not stuck */
        static St t;
        t = *s;
        flip_units(&t, t.L);
        Word y = attach3_choose(&t);
        if (!is_attach_word(&t, &y) || short_search(&t, look_H, look_NB)) {
            g_switches++;
            return w1(-1, s->L);
        }
    }
    if (look_deep == 5) {                 /* batch the chain of blocks facing away */
        static int a[MAXN];
        if (batch_chain(s, a) >= 1) { Word x; x.len = 0; return x; }
        return w;
    }
    if (look_deep == 4) {                 /* hybrid: join only when the chain ends at W */
        int q = outer(s, 0, utop(s, 0)), W = unit_of(s, q);
        int e = outer(s, W, utop(s, W));
        if (e < 0 || end_kind(s, e) == K_FREE) {
            Word x; x.len = 3;
            x.ins[0].v = -1; x.ins[0].off = 1;
            x.ins[1].v = utop(s, W); x.ins[1].off = 1;
            x.ins[2].v = ubot(s, 0); x.ins[2].off = 0;
            return x;
        }
        return w;
    }
    if (look_deep == 1) {                 /* join J and W the hard way: flip J, then the BB join */
        int q = outer(s, 0, utop(s, 0)), W = unit_of(s, q);
        Word x; x.len = 3;
        x.ins[0].v = -1; x.ins[0].off = 1;
        x.ins[1].v = utop(s, W); x.ins[1].off = 1;
        x.ins[2].v = ubot(s, 0); x.ins[2].off = 0;
        return x;
    }
    if (look_deep == 2) {                 /* least-debt continuation of debt at most 1 */
        ss_limit = 1;
        int h = short_search(s, look_H, look_NB);
        ss_limit = 0;
        if (h) {
            Word x; x.len = h;
            for (int i = 0; i < h; i++) { x.ins[i].v = -1; x.ins[i].off = ss_seq[i]; }
            return x;
        }
    }
    if (look_deep == 3) {                 /* flip J, then C2 on its free side */
        int qs = outer(s, 0, ubot(s, 0)), r = qs ^ 1;
        Word x; x.len = 4;
        x.ins[0].v = -1; x.ins[0].off = 1;
        x.ins[1].v = qs; x.ins[1].off = 0;
        if (unit_of(s, r) > unit_of(s, qs)) { x.ins[2].v = r; x.ins[2].off = 1; x.ins[3].v = qs; x.ins[3].off = 0; }
        else { x.ins[2].v = qs; x.ins[2].off = 1; x.ins[3].v = r; x.ins[3].off = 0; }
        return x;
    }
    return w;
}
static int play_look(const int *P, int n, Tape *tape) {
    static St s;
    static Tape local;
    init_state(&s, P, n);
    int nu0 = s.nu;
    if (!tape) tape = &local;
    tape->len = 0;
    for (int guard = 0; s.nfree; guard++) {
        if (guard >= 20 * n) { fprintf(stderr, "look player did not finish\n"); exit(4); }
        Word w = look_choose(&s);
        if (w.len == 0) apply_batch(&s, tape);
        else apply_word(&s, &w, tape);
    }
    return tape->len - (nu0 - 2 * s.nblock);
}

static int play_attach2(const int *P, int n, Tape *tape) {
    static St s;
    static Tape local;
    init_state(&s, P, n);
    int nu0 = s.nu;
    if (!tape) tape = &local;
    tape->len = 0;
    for (int guard = 0; s.nfree; guard++) {
        if (guard >= 20 * n) { fprintf(stderr, "attach2 player did not finish\n"); exit(4); }
        Word w = attach2_choose(&s);
        apply_word(&s, &w, tape);
    }
    return tape->len - (nu0 - 2 * s.nblock);
}

static int play_attach(const int *P, int n, Tape *tape) {
    static St s;
    init_state(&s, P, n);
    int nu0 = s.nu, flips = 0;
    if (tape) tape->len = 0;
    for (int guard = 0; s.nfree && guard < 20 * n; guard++) {
        Word w = attach_choose(&s);
        int before = tape ? tape->len : 0;
        Tape local; local.len = 0;
        apply_word(&s, &w, tape ? tape : &local);
        flips += (tape ? tape->len - before : local.len);
    }
    if (s.nfree) { fprintf(stderr, "attach player did not finish\n"); exit(4); }
    return flips - (nu0 - 2 * s.nblock);
}

/* ---------------- phi players ---------------- */
/* nu, phi and top_alive of the stack in s->p without unit arrays */
static void eval_light(const St *s, int *nu, int *phi, int *alive) {
    int n = s->n;
    const int *p = s->p;
    static int ins[MAXN];
    for (int i = 0; i < n; i++) {
        int v = p[i] ^ 1;
        ins[i] = (i > 0 && p[i - 1] == v) || (i < n - 1 && p[i + 1] == v);
    }
    int nf = 0, nb = 0;
    for (int i = 0; i < n; i++) {
        if (!ins[i]) nf++;
        else if (i == 0 || !ins[i - 1] || !tadj(p[i - 1], p[i], n)) nb++;
    }
    stamp_now++;
    int A = 0;
    for (int k = 0; k < n; k++) {
        if (ins[k]) continue;
        int q = p[k];
        int att = (k > 0 && ins[k - 1] && tadj(p[k - 1], q, n)) ||
                  (k < n - 1 && ins[k + 1] && tadj(p[k + 1], q, n));
        if (att && stamp_arr[q >> 1] != stamp_now) { stamp_arr[q >> 1] = stamp_now; A++; }
    }
    *nu = 3 * nf / 2 + 2 * nb;
    *phi = *nu - 2 * A;
    if (!ins[0]) { *alive = 1; return; }
    int e = 1;
    while (e < n && ins[e] && tadj(p[e - 1], p[e], n)) e++;
    int ends[2] = { p[0], p[e - 1] };
    *alive = 0;
    for (int t = 0; t < 2; t++) {
        int v = ends[t], q = -1;
        int c1 = (v + 1) % n, c2 = (v - 1 + n) % n;
        if (s->pos[c1] >= e) q = c1;
        else if (s->pos[c2] >= e) q = c2;
        if (q < 0) { *alive = 1; return; }
        int k = s->pos[q];
        if (!ins[k]) { *alive = 1; return; }
        int is_top = (k == 0) || !ins[k - 1] || !tadj(p[k - 1], q, n);
        if (is_top) { *alive = 1; return; }
    }
}

typedef struct { double val; int len; int seq[3]; int score; int found; } Best;

static void consider(Best *b, int base_phi, int nu_base, int len, const int *seq,
                     int nu_a, int phi_a, int alive) {
    int drop = base_phi - phi_a;
    if (drop <= 0 && nu_a == nu_base) return;
    int score = drop - len;
    double val = (double)score + (alive ? 0.6 : 0.0) + 1e-3 * (double)(nu_base - nu_a);
    if (!b->found || val > b->val) {
        b->found = 1; b->val = val; b->len = len; b->score = score;
        for (int i = 0; i < len; i++) b->seq[i] = seq[i];
    }
}

static int landings(const St *s, int *out) {
    int c = 0, n = s->n;
    int top = utop(s, 0);
    for (int i = 1; i < s->L; i++) {
        if (!s->ukind[0] && !s->ukind[i] && utop(s, i) == (top ^ 1)) out[c++] = i;
        else if (s->ukind[0] && s->ukind[i] && tadj(top, utop(s, i), n)) out[c++] = i;
    }
    return c;
}

static Best phi_step(St *s) {
    Best best; best.found = 0; best.val = 0; best.score = 0; best.len = 0;
    int base_phi = s->phi, nu_base = s->nu;
    int L = s->L;
    static int base_ustart[MAXN + 1];
    memcpy(base_ustart, s->ustart, (L + 1) * sizeof(int));
    static St ua;
    for (int a = 1; a <= L; a++) {
        ua = *s;
        flip_len(&ua, base_ustart[a]);
        decompose(&ua);
        int alive, nu, ph;
        eval_light(&ua, &nu, &ph, &alive);
        int seq[3] = { a, 0, 0 };
        consider(&best, base_phi, nu_base, 1, seq, nu, ph, alive);
        for (int b = 1; b <= ua.L; b++) {
            /* Exact pre-check: a move changes nothing unless the junction it
             * creates (old top value against the top value of unit b) is a
             * bond or a free-block target adjacency. Losing an attachment
             * only raises phi, and the Python reference skips those moves. */
            if (b == ua.L) continue;
            {
                int x0 = ua.p[0], xk = ua.p[ua.ustart[b]];
                int k0 = ua.ukind[0], kk = ua.ukind[b];
                int bond = (!k0 && !kk && xk == (x0 ^ 1)) || (k0 && kk && tadj(x0, xk, s->n));
                int att = (k0 != kk) && tadj(x0, xk, s->n);
                if (!bond && !att) continue;
            }
            int lb = ua.ustart[b];
            flip_len(&ua, lb);
            eval_light(&ua, &nu, &ph, &alive);
            seq[1] = b;
            consider(&best, base_phi, nu_base, 2, seq, nu, ph, alive);
            flip_len(&ua, lb);
        }
    }
    if (!best.found || best.score < 0) {
        static St ub;
        static int land[MAXN];
        for (int a = 1; a <= L; a++) {
            ua = *s;
            flip_len(&ua, base_ustart[a]);
            decompose(&ua);
            for (int b = 1; b <= ua.L; b++) {
                ub = ua;
                flip_len(&ub, ua.ustart[b]);
                decompose(&ub);
                int c = landings(&ub, land);
                for (int i = 0; i < c; i++) {
                    int lc = ub.ustart[land[i]];
                    flip_len(&ub, lc);
                    int alive, nu, ph;
                    eval_light(&ub, &nu, &ph, &alive);
                    int seq[3] = { a, b, land[i] };
                    consider(&best, base_phi, nu_base, 3, seq, nu, ph, alive);
                    flip_len(&ub, lc);
                }
            }
        }
    }
    return best;
}

static int resolving_word(const St *s, Word *out) {
    static int qi[MAXN], ki[MAXN];
    if (!s->ukind[0]) {
        int pv = utop(s, 0) ^ 1, pi = unit_of(s, pv);
        int c = attachments(s, qi, ki);
        int hit = 0, top_att = 0;
        for (int i = 0; i < c; i++) {
            if (qi[i] == pi && ki[i] == pi - 1) hit = 1;
            if (qi[i] == 0) top_att = 1;
        }
        if (hit && !top_att) { *out = cash_word(s, pi, pi - 1); return 1; }
        return 0;
    }
    int qs = outer(s, 0, ubot(s, 0));
    if (qs >= 0 && s->L > 1 && !s->ukind[1] && utop(s, 1) == qs) {
        *out = w2(-1, 2, qs ^ 1, 0);
        return 1;
    }
    return 0;
}

static int play_phi(const int *P, int n, int disciplined, Tape *tape) {
    static St s;
    init_state(&s, P, n);
    int nu0 = s.nu, flips = 0;
    if (tape) tape->len = 0;
    for (int guard = 0; s.nfree; guard++) {
        if (guard >= 10 * n) { fprintf(stderr, "phi player did not finish\n"); exit(4); }
        Best b = phi_step(&s);
        if (!b.found) { fprintf(stderr, "phi player found no move\n"); exit(4); }
        if (disciplined && b.score < 0) {
            Word w;
            if (resolving_word(&s, &w)) {
                int before = tape ? tape->len : 0;
                Tape local; local.len = 0;
                apply_word(&s, &w, tape ? tape : &local);
                flips += tape ? tape->len - before : local.len;
                continue;
            }
        }
        for (int i = 0; i < b.len; i++) {
            if (tape) tape->cut[tape->len++] = s.ustart[b.seq[i]];
            flip_units(&s, b.seq[i]);
            flips++;
        }
    }
    return flips - (nu0 - 2 * s.nblock);
}

/* ---------------- beam player (src/probe_unit_game.py, beam_play) ---------------- */
static int beam_width = 200;

typedef struct { uint64_t key; int flips; } HEnt;
static HEnt *htab = NULL;
static size_t hcap = 0, hcount = 0;
static uint64_t zobv[MAXN * MAXN];  /* zobv[pos * MAXN + value], filled lazily */
static int zob_ready = 0;

static uint64_t splitmix(uint64_t *x) {
    uint64_t z = (*x += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}
static uint64_t perm_key(const int *p, int n) {
    if (!zob_ready) {
        uint64_t x = 12345;
        for (long i = 0; i < (long)MAXN * MAXN; i++) zobv[i] = splitmix(&x);
        zob_ready = 1;
    }
    uint64_t h = 0;
    for (int i = 0; i < n; i++) h ^= zobv[(long)i * MAXN + p[i]];
    return h | 1;
}
static void hclear(size_t need) {
    size_t cap = 1;
    while (cap < 2 * need + 16) cap <<= 1;
    if (cap != hcap) { free(htab); htab = calloc(cap, sizeof(HEnt)); hcap = cap; }
    else memset(htab, 0, hcap * sizeof(HEnt));
    hcount = 0;
}
static void hgrow(void) {
    size_t oc = hcap;
    HEnt *old = htab;
    hcap = oc * 2;
    htab = calloc(hcap, sizeof(HEnt));
    if (!htab) { fprintf(stderr, "out of memory in beam table\n"); exit(5); }
    size_t m = hcap - 1;
    for (size_t j = 0; j < oc; j++) {
        if (!old[j].key) continue;
        size_t i = old[j].key & m;
        while (htab[i].key) i = (i + 1) & m;
        htab[i] = old[j];
    }
    free(old);
}
/* returns 1 if the state should be skipped, else records flips */
static int hvisit(uint64_t key, int flips) {
    if (2 * (hcount + 1) > hcap) hgrow();
    size_t m = hcap - 1, i = key & m;
    while (htab[i].key) {
        if (htab[i].key == key) {
            if (htab[i].flips <= flips) return 1;
            htab[i].flips = flips;
            return 0;
        }
        i = (i + 1) & m;
    }
    htab[i].key = key; htab[i].flips = flips; hcount++;
    return 0;
}

typedef struct { int flips, nu, gen; int *p; int *word; } BNode;
static int bnode_cmp(const void *x, const void *y) {
    const BNode *a = x, *b = y;
    long ka = a->flips + a->nu, kb = b->flips + b->nu;  /* running debt up to a constant */
    if (ka != kb) return ka < kb ? -1 : 1;
    return a->gen < b->gen ? -1 : (a->gen > b->gen);
}

static int play_beam(const int *P, int n, Tape *tape) {
    static St s;
    init_state(&s, P, n);
    int nu0 = s.nu;
    int W = beam_width, maxdepth = 3 * n;
    size_t maxnodes = (size_t)W * (n + 1);
    int *pool = malloc(sizeof(int) * (size_t)(2 * W + maxnodes) * n);
    int *wpool = malloc(sizeof(int) * (size_t)(2 * W + maxnodes) * (maxdepth + 1));
    BNode *front = malloc(sizeof(BNode) * W), *nxt = malloc(sizeof(BNode) * maxnodes);
    int nf = 1;
    hclear((size_t)W * n * 8);
    front[0].p = pool; front[0].word = wpool; memcpy(front[0].p, P, n * sizeof(int));
    front[0].flips = 0; front[0].nu = nu0; front[0].gen = 0;
    hvisit(perm_key(P, n), 0);
    int best = 1 << 30, bestlen = 0;
    static int bestword[8 * MAXN];
    int *fp = pool + (size_t)W * n, *fw = wpool + (size_t)W * (maxdepth + 1);  /* next frontier storage */
    int *cur_p = pool, *cur_w = wpool;
    for (int depth = 0; depth < maxdepth && nf; depth++) {
        int nn = 0;
        for (int f = 0; f < nf; f++) {
            St *u = &s;
            init_state(u, front[f].p, n);
            int L = u->L;
            static int ust[MAXN + 1];
            memcpy(ust, u->ustart, (L + 1) * sizeof(int));
            for (int k = 1; k <= L; k++) {
                flip_len(u, ust[k]);
                int fl = front[f].flips + 1;
                uint64_t key = perm_key(u->p, n);
                if (!hvisit(key, fl)) {
                    decompose(u);
                    if (!u->nfree) {
                        int debt = fl - (nu0 - 2 * u->nblock);
                        if (debt < best) {
                            best = debt; bestlen = fl;
                            memcpy(bestword, front[f].word, (fl - 1) * sizeof(int));
                            bestword[fl - 1] = ust[k];
                        }
                    } else if (nn < (int)maxnodes) {
                        BNode *b = &nxt[nn];
                        b->p = fp + (size_t)nn * n; b->word = fw + (size_t)nn * (maxdepth + 1);
                        memcpy(b->p, u->p, n * sizeof(int));
                        memcpy(b->word, front[f].word, (fl - 1) * sizeof(int));
                        b->word[fl - 1] = ust[k];
                        b->flips = fl; b->nu = u->nu; b->gen = nn;
                        nn++;
                    }
                }
                flip_len(u, ust[k]);
            }
        }
        if (!nn) break;
        qsort(nxt, nn, sizeof(BNode), bnode_cmp);
        nf = nn < W ? nn : W;
        /* copy the kept nodes into the current-frontier storage */
        for (int i = 0; i < nf; i++) {
            memcpy(cur_p + (size_t)i * n, nxt[i].p, n * sizeof(int));
            memcpy(cur_w + (size_t)i * (maxdepth + 1), nxt[i].word, nxt[i].flips * sizeof(int));
            front[i] = nxt[i];
            front[i].p = cur_p + (size_t)i * n;
            front[i].word = cur_w + (size_t)i * (maxdepth + 1);
        }
    }
    if (tape) { tape->len = bestlen; memcpy(tape->cut, bestword, bestlen * sizeof(int)); }
    free(pool); free(wpool); free(front); free(nxt);
    if (best == (1 << 30)) { fprintf(stderr, "beam found no complete play\n"); exit(4); }
    return best;
}

static int hunter_B(const int *P, int n) {
    static St s;
    init_state(&s, P, n);
    return s.nblock;
}
static int hunter_F(const int *P, int n) {
    static St s;
    init_state(&s, P, n);
    return s.nfree / 2;
}

static int hunter_nu2(const int *P, int n) {          /* 2 nu = 3 S + 4 B */
    static St t;
    init_state(&t, P, n);
    return 3 * t.nfree + 4 * t.nblock;
}
static int play(const char *who, const int *P, int n);
/* dual:PLAYER plays PLAYER under both partner matchings, (2i, 2i+1) and
 * (2i+1, 2i+2), the second by relabelling v -> v+1 (mod n). Both give
 * f(P) <= nu_X(P) + debt_X(P) + 4, since relabelling is a rotation of the
 * target cycle. Returns the better bound minus nu(P) under the first
 * matching, so that callers subtracting B0 compare with the first matching's
 * debt - B0 (rounded up to whole flips). */
static int play_dual(const char *who, const int *P, int n) {
    static int Q[MAXN];
    int a2 = hunter_nu2(P, n) + 2 * play(who, P, n);
    for (int i = 0; i < n; i++) Q[i] = (P[i] + 1) % n;
    int b2 = hunter_nu2(Q, n) + 2 * play(who, Q, n);
    int m2 = (a2 < b2 ? a2 : b2) - hunter_nu2(P, n);
    return m2 >= 0 ? (m2 + 1) / 2 : -((-m2) / 2);
}
static int play(const char *who, const int *P, int n) {
    if (!strncmp(who, "dual:", 5)) return play_dual(who + 5, P, n);
    if (!strncmp(who, "plus:", 5) || !strncmp(who, "min:", 4)) {
        /* control: plus:X+Y (sum of two players under the first matching, plus B0, so
         * callers subtracting B0 get each minus B0) and min:X+Y (the better of the two) */
        int is_min = who[1] == 'i';
        char buf[64];
        strncpy(buf, who + (is_min ? 4 : 5), sizeof buf - 1); buf[sizeof buf - 1] = 0;
        char *plus = strchr(buf, '+');
        if (!plus) { fprintf(stderr, "expected X+Y\n"); exit(2); }
        *plus = 0;
        int a = play(buf, P, n), b = play(plus + 1, P, n);
        return is_min ? (a < b ? a : b) : a + b - hunter_B(P, n);
    }
    if (!strncmp(who, "sum:", 4)) {      /* first plus second matching (second scaled as in dual), plus B0 */
        static int Q[MAXN];
        for (int i = 0; i < n; i++) Q[i] = (P[i] + 1) % n;
        int a2 = 2 * play(who + 4, P, n);
        int b2 = hunter_nu2(Q, n) + 2 * play(who + 4, Q, n) - hunter_nu2(P, n);
        int m2 = a2 + b2;           /* callers subtract B0 once; the sum carries it twice */
        return (m2 >= 0 ? (m2 + 1) / 2 : -((-m2) / 2)) - hunter_B(P, n);
    }
    if (!strncmp(who, "pen:", 4)) {      /* first matching's debt, minus 3 per unit the second matching is below 0 */
        int a = play(who + 4, P, n), b;
        static int Q[MAXN];
        for (int i = 0; i < n; i++) Q[i] = (P[i] + 1) % n;
        int m2 = hunter_nu2(Q, n) + 2 * play(who + 4, Q, n) - hunter_nu2(P, n);
        b = m2 >= 0 ? (m2 + 1) / 2 : -((-m2) / 2);
        return a + 3 * (b - hunter_B(P, n) < 0 ? b - hunter_B(P, n) : 0);
    }
    if (!strncmp(who, "alt:", 4)) {      /* PLAYER under the second matching only, minus nu(P) as in dual */
        static int Q[MAXN];
        for (int i = 0; i < n; i++) Q[i] = (P[i] + 1) % n;
        int m2 = hunter_nu2(Q, n) + 2 * play(who + 4, Q, n) - hunter_nu2(P, n);
        return m2 >= 0 ? (m2 + 1) / 2 : -((-m2) / 2);
    }
    if (!strcmp(who, "attach")) return play_attach(P, n, NULL);
    if (!strcmp(who, "phi")) return play_phi(P, n, 0, NULL);
    if (!strcmp(who, "disc")) return play_phi(P, n, 1, NULL);
    if (!strcmp(who, "port")) {
        int a = play_attach(P, n, NULL), b = play_phi(P, n, 0, NULL), c = play_phi(P, n, 1, NULL);
        int m = a < b ? a : b;
        return m < c ? m : c;
    }
    if (!strcmp(who, "beam")) return play_beam(P, n, NULL);
    if (!strcmp(who, "attach2")) return play_attach2(P, n, NULL);
    if (!strcmp(who, "attach3")) return play_attach3(P, n, NULL);
    if (!strcmp(who, "look")) return play_look(P, n, NULL);
    if (!strcmp(who, "look8N")) {      /* deep stuck tops met by look8 (plus B0) */
        int o = look_H; look_H = 8; g_look_attach = 0;
        play_look(P, n, NULL);
        look_H = o;
        return (int)g_look_attach + hunter_B(P, n);
    }
    if (!strcmp(who, "hyb8")) {         /* look8, joining J and W when the chain ends at W */
        int oh = look_H; look_H = 8; look_deep = 4;
        int d = play_look(P, n, NULL);
        look_H = oh; look_deep = 0;
        return d;
    }
    if (!strncmp(who, "park:", 5)) {      /* park:PLAYER, PLAYER one of the rand3 family, parking instead of attaching */
        rand_park = 1;
        int d = play(who + 5, P, n);
        rand_park = 0;
        return d;
    }
    if (!strncmp(who, "rand3_", 6)) return play_rand3(P, n, (uint64_t)atol(who + 6), NULL);
    if (!strncmp(who, "ratt", 4)) {       /* rattK: twice the mean number of attach moves of rand3 over K seeds, plus B0 */
        int K = atoi(who + 4);
        long before = g_rs_attach;
        for (int k = 1; k <= K; k++) play_rand3(P, n, (uint64_t)k, NULL);
        long a = g_rs_attach - before;
        return (int)((2 * a + K - 1) / K) + hunter_B(P, n);
    }
    if (!strncmp(who, "ravg", 4) || !strncmp(who, "rmin", 4)) {   /* ravgK / rminK: mean (rounded up) / best of K seeds */
        int K = atoi(who + 4), mn = 1 << 30;
        long sum = 0;
        for (int k = 1; k <= K; k++) { int d = play_rand3(P, n, (uint64_t)k, NULL); sum += d; if (d < mn) mn = d; }
        if (who[1] == 'm') return mn;
        return (int)((sum >= 0 ? sum + K - 1 : sum) / K);
    }
    if (!strncmp(who, "ends", 4)) {     /* endsH<k>: look with horizon k that switches ends at deep stuck tops */
        int oh = look_H; look_H = who[4] ? atoi(who + 4) : 8; look_switch = 1;
        int d = play_look(P, n, NULL);
        look_H = oh; look_switch = 0;
        return d;
    }
    if (!strncmp(who, "batch", 5)) {    /* batchH<k>: look with horizon k, batching the chain at deep tops */
        int oh = look_H; look_H = who[5] ? atoi(who + 5) : 8; look_deep = 5;
        int d = play_look(P, n, NULL);
        look_H = oh; look_deep = 0;
        return d;
    }
    if (!strcmp(who, "look8")) who = "lookH8";
    if (!strncmp(who, "lookH", 5)) {    /* look with horizon H (at most MAXW) */
        int o = look_H; look_H = atoi(who + 5);
        int d = play_look(P, n, NULL);
        look_H = o;
        return d;
    }
    if (!strncmp(who, "lookDN", 6)) {   /* deep stuck tops met by variant k (plus B0) */
        look_deep = who[6] - '0'; g_look_attach = 0;
        play_look(P, n, NULL);
        look_deep = 0;
        return (int)g_look_attach + hunter_B(P, n);
    }
    if (!strncmp(who, "lookD", 5)) { look_deep = who[5] - '0'; int d = play_look(P, n, NULL); look_deep = 0; return d; }
    if (!strcmp(who, "lookN")) {       /* attach moves the look player still makes (plus B0) */
        g_look_attach = 0;
        play_look(P, n, NULL);
        return (int)g_look_attach + hunter_B(P, n);
    }
    if (!strcmp(who, "attachN")) {     /* number of attach moves (plus B0, which callers subtract) */
        g_attach_moves = 0;
        play_attach(P, n, NULL);
        return (int)g_attach_moves + hunter_B(P, n);
    }
    if (!strcmp(who, "fastport")) {            /* attach and disciplined only */
        int a = play_attach(P, n, NULL), c = play_phi(P, n, 1, NULL);
        return a < c ? a : c;
    }
    fprintf(stderr, "unknown player %s\n", who);
    exit(2);
}

/* ---------------- random numbers ---------------- */
static uint64_t rs = 88172645463325252ULL;
static inline uint64_t rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static inline double urand(void) { return (rnd() >> 11) * (1.0 / 9007199254740992.0); }
static inline int irand(int m) { return (int)(rnd() % (uint64_t)m); }

static void shuffle(int *a, int n) {
    for (int i = n - 1; i > 0; i--) { int j = irand(i + 1); int t = a[i]; a[i] = a[j]; a[j] = t; }
}

static void print_stack(const int *P, int n) {
    printf("[");
    for (int i = 0; i < n; i++) printf(i ? ", %d" : "%d", P[i]);
    printf("]\n");
}

static void anneal(const char *who, int n, long iters, const int *seedP) {
    static int cur[MAXN], best[MAXN], Q[MAXN];
    if (seedP) memcpy(cur, seedP, n * sizeof(int));
    else { for (int i = 0; i < n; i++) cur[i] = i; shuffle(cur, n); }
    int cs = play(who, cur, n) - hunter_B(cur, n);
    int bs = cs;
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
                printf("it %ld best %d F0 %d (%lds)\n", it, bs, hunter_F(best, n), (long)(time(NULL) - t0));
                fflush(stdout);
            }
        }
    }
    printf("FINAL %s n=%d iters=%ld best debt-B0 %d F0 %d per-pair %.4f (%lds)\n", who, n, iters, bs,
           hunter_F(best, n), (double)bs / hunter_F(best, n), (long)(time(NULL) - t0));
    print_stack(best, n);
    fflush(stdout);
}

/* Build a stack from K copies of a cell of size m (m even). Copy at position
 * slot i uses value block vb[i] (values vb[i]*m ..), is mirrored in value
 * (v -> m-1-v, which keeps partners) if mir[i], and reversed in position if
 * rev[i]. */
static void build_cells(const int *cell, int m, int K, const int *vb, const int *mir, const int *rev, int *P) {
    for (int i = 0; i < K; i++)
        for (int j = 0; j < m; j++) {
            int v = cell[rev[i] ? m - 1 - j : j];
            if (mir[i]) v = m - 1 - v;
            P[i * m + j] = v + vb[i] * m;
        }
}

static void anneal_cells(const char *who, const int *cell, int m, int K, long iters) {
    static int vb[MAXN], mir[MAXN], rev[MAXN], P[MAXN];
    static int bvb[MAXN], bmir[MAXN], brev[MAXN];
    int n = K * m;
    for (int i = 0; i < K; i++) { vb[i] = i; mir[i] = 0; rev[i] = 0; }
    build_cells(cell, m, K, vb, mir, rev, P);
    int cs = play(who, P, n) - hunter_B(P, n), bs = cs;
    memcpy(bvb, vb, K * sizeof(int)); memcpy(bmir, mir, K * sizeof(int)); memcpy(brev, rev, K * sizeof(int));
    time_t t0 = time(NULL);
    for (long it = 0; it < iters; it++) {
        double T = pow(0.03, (double)it / (double)(iters > 1 ? iters - 1 : 1));
        int a = irand(K), b = irand(K), kind = irand(4);
        int sv[4] = { vb[a], vb[b], mir[a], rev[a] };
        if (kind == 0) { int t = vb[a]; vb[a] = vb[b]; vb[b] = t; }
        else if (kind == 1) mir[a] ^= 1;
        else if (kind == 2) rev[a] ^= 1;
        else {  /* swap whole copies between slots */
            int t = vb[a]; vb[a] = vb[b]; vb[b] = t;
            t = mir[a]; mir[a] = mir[b]; mir[b] = t;
            t = rev[a]; rev[a] = rev[b]; rev[b] = t;
        }
        build_cells(cell, m, K, vb, mir, rev, P);
        int sc = play(who, P, n) - hunter_B(P, n);
        if (sc >= cs || urand() < exp((sc - cs) / T)) {
            cs = sc;
            if (sc > bs) {
                bs = sc;
                memcpy(bvb, vb, K * sizeof(int)); memcpy(bmir, mir, K * sizeof(int)); memcpy(brev, rev, K * sizeof(int));
                printf("it %ld best %d F0 %d (%lds)\n", it, bs, hunter_F(P, n), (long)(time(NULL) - t0));
                fflush(stdout);
            }
        } else {   /* undo */
            if (kind == 0) { vb[a] = sv[0]; vb[b] = sv[1]; }
            else if (kind == 1) mir[a] = sv[2];
            else if (kind == 2) rev[a] = sv[3];
            else {
                int t = vb[a]; vb[a] = vb[b]; vb[b] = t;
                t = mir[a]; mir[a] = mir[b]; mir[b] = t;
                t = rev[a]; rev[a] = rev[b]; rev[b] = t;
            }
        }
    }
    build_cells(cell, m, K, bvb, bmir, brev, P);
    printf("FINAL cells %s m=%d K=%d n=%d iters=%ld best debt-B0 %d F0 %d per-pair %.4f (%lds)\n", who, m, K, n,
           iters, bs, hunter_F(P, n), (double)bs / hunter_F(P, n), (long)(time(NULL) - t0));
    print_stack(P, n);
    fflush(stdout);
}

/* Insert a new partner pair (2i, 2i+1) into S (size m): values >= 2i shift up
 * by 2, the new values go to positions a < b of the result, low value first
 * if lowfirst. */
static void insert_pair(const int *S, int m, int i, int a, int b, int lowfirst, int *out) {
    int lo = lowfirst ? 2 * i : 2 * i + 1, hi = lowfirst ? 2 * i + 1 : 2 * i;
    int k = 0;
    for (int pos = 0; pos < m + 2; pos++) {
        if (pos == a) out[pos] = lo;
        else if (pos == b) out[pos] = hi;
        else { int v = S[k++]; out[pos] = v >= 2 * i ? v + 2 : v; }
    }
}

/* insert the two consecutive values c, c+1 (shifting values >= c up by 2) at
 * stack positions a < b; unlike insert_pair, c may be odd, so neither partner
 * matching is favoured */
static void insert_values(const int *S, int m, int c, int a, int b, int lowfirst, int *out) {
    int lo = lowfirst ? c : c + 1, hi = lowfirst ? c + 1 : c;
    int k = 0;
    for (int pos = 0; pos < m + 2; pos++) {
        if (pos == a) out[pos] = lo;
        else if (pos == b) out[pos] = hi;
        else { int v = S[k++]; out[pos] = v >= c ? v + 2 : v; }
    }
}
static int grow_sym = 0;
static void grow(const char *who, const int *start, int m, int target, int tries, int polish) {
    static int S[MAXN], T[MAXN], B[MAXN];
    memcpy(S, start, m * sizeof(int));
    int cs = play(who, S, m) - hunter_B(S, m);
    printf("n %d debt-B0 %d F0 %d per-pair %.4f\n", m, cs, hunter_F(S, m), (double)cs / hunter_F(S, m));
    time_t t0 = time(NULL);
    while (m < target) {
        int best = -1000000;
        for (int t = 0; t < tries; t++) {
            int i = irand(m / 2 + 1);
            int a = irand(m + 2), b = irand(m + 1);
            if (b >= a) b++;
            if (a > b) { int x = a; a = b; b = x; }
            if (grow_sym) insert_values(S, m, irand(m + 1), a, b, irand(2), T);
            else insert_pair(S, m, i, a, b, irand(2), T);
            int sc = play(who, T, m + 2) - hunter_B(T, m + 2);
            if (sc > best) { best = sc; memcpy(B, T, (m + 2) * sizeof(int)); }
        }
        m += 2;
        memcpy(S, B, m * sizeof(int));
        cs = best;
        for (int t = 0; t < polish; t++) {      /* greedy polish: keep moves that do not lose */
            memcpy(T, S, m * sizeof(int));
            int i = irand(m), j = irand(m - 1);
            if (j >= i) j++;
            if (i > j) { int x = i; i = j; j = x; }
            if (urand() < 0.5) { int x = T[i]; T[i] = T[j]; T[j] = x; }
            else for (int u = i, v = j; u < v; u++, v--) { int x = T[u]; T[u] = T[v]; T[v] = x; }
            int sc = play(who, T, m) - hunter_B(T, m);
            if (sc >= cs) { cs = sc; memcpy(S, T, m * sizeof(int)); }
        }
        printf("n %d debt-B0 %d F0 %d per-pair %.4f (%lds)\n", m, cs, hunter_F(S, m),
               (double)cs / hunter_F(S, m), (long)(time(NULL) - t0));
        if (m % 20 == 0) { printf("stack n=%d ", m); print_stack(S, m); }
        fflush(stdout);
    }
    printf("FINAL grow %s n=%d debt-B0 %d F0 %d per-pair %.4f\n", who, m, cs, hunter_F(S, m),
           (double)cs / hunter_F(S, m));
    print_stack(S, m);
    fflush(stdout);
}

/* Late-game adversary: stacks made of K blocks of BL values and M free
 * pairs. The value circle is a cyclic list of tokens (K block tokens, M
 * free-pair tokens); the stack lists each block token once with an
 * orientation bit and each free token twice, once per value. Annealing moves
 * units in the stack, flips blocks, reverses runs of units and moves tokens
 * on the value circle. Objective: debt minus B0. */
#define LATE_MT 512
static int late_ntok, late_K, late_tok[LATE_MT], late_len[LATE_MT], late_start[LATE_MT];
static int late_nu, late_ut[MAXN], late_us[MAXN];
static void late_build(int *P) {
    int v = 0, k = 0;
    for (int i = 0; i < late_ntok; i++) { late_start[late_tok[i]] = v; v += late_len[late_tok[i]]; }
    for (int u = 0; u < late_nu; u++) {
        int t = late_ut[u], s0 = late_start[t], L = late_len[t];
        if (t < late_K) for (int j = 0; j < L; j++) P[k++] = late_us[u] ? s0 + L - 1 - j : s0 + j;
        else P[k++] = s0 + late_us[u];
    }
}
static void late_swap(int i, int j) {
    int x = late_ut[i], y = late_us[i];
    late_ut[i] = late_ut[j]; late_us[i] = late_us[j]; late_ut[j] = x; late_us[j] = y;
}
static void anneal_late(const char *who, int K, int M, int BL, long iters) {
    static int P[MAXN], bt[MAXN], bs[MAXN], btok[LATE_MT], st[MAXN], ss[MAXN], stok[LATE_MT];
    if (K * BL + 2 * M > MAXN || K + M > LATE_MT || BL < 2 || BL % 2) { fprintf(stderr, "late: bad sizes\n"); exit(2); }
    late_K = K; late_ntok = K + M; late_nu = 0;
    for (int i = 0; i < late_ntok; i++) { late_tok[i] = i; late_len[i] = i < K ? BL : 2; }
    shuffle(late_tok, late_ntok);
    for (int t = 0; t < K; t++) { late_ut[late_nu] = t; late_us[late_nu++] = irand(2); }
    for (int t = K; t < late_ntok; t++)
        for (int j = 0; j < 2; j++) { late_ut[late_nu] = t; late_us[late_nu++] = j; }
    for (int i = late_nu - 1; i > 0; i--) late_swap(i, irand(i + 1));
    int n = K * BL + 2 * M;
    late_build(P);
    int cs = play(who, P, n) - hunter_B(P, n), best = cs;
    memcpy(bt, late_ut, sizeof bt); memcpy(bs, late_us, sizeof bs); memcpy(btok, late_tok, sizeof btok);
    time_t t0 = time(NULL);
    for (long it = 0; it < iters; it++) {
        double T = 1.5 * pow(0.02, (double)it / (double)(iters > 1 ? iters - 1 : 1));
        memcpy(st, late_ut, late_nu * sizeof(int)); memcpy(ss, late_us, late_nu * sizeof(int));
        memcpy(stok, late_tok, late_ntok * sizeof(int));
        int kind = irand(5), a = irand(late_nu), b = irand(late_nu);
        if (kind == 0) late_swap(a, b);
        else if (kind == 1) {
            if (late_ut[a] >= K) continue;
            late_us[a] ^= 1;
        } else if (kind == 2) {                       /* move one unit */
            if (a < b) for (int i = a; i < b; i++) late_swap(i, i + 1);
            else for (int i = a; i > b; i--) late_swap(i, i - 1);
        } else if (kind == 3) {                       /* reverse a run of units, flipping its blocks */
            if (a > b) { int x = a; a = b; b = x; }
            for (int i = a, j = b; i < j; i++, j--) late_swap(i, j);
            for (int i = a; i <= b; i++) if (late_ut[i] < K) late_us[i] ^= 1;
        } else {                                      /* move a token on the value circle */
            a = irand(late_ntok); b = irand(late_ntok);
            int x = late_tok[a];
            if (a < b) for (int i = a; i < b; i++) late_tok[i] = late_tok[i + 1];
            else for (int i = a; i > b; i--) late_tok[i] = late_tok[i - 1];
            late_tok[b] = x;
        }
        late_build(P);
        int sc = play(who, P, n) - hunter_B(P, n);
        if (sc >= cs || urand() < exp((sc - cs) / T)) {
            cs = sc;
            if (sc > best) {
                best = sc;
                memcpy(bt, late_ut, sizeof bt); memcpy(bs, late_us, sizeof bs); memcpy(btok, late_tok, sizeof btok);
                printf("it %ld best %d F0 %d B0 %d (%lds)\n", it, best, hunter_F(P, n), hunter_B(P, n),
                       (long)(time(NULL) - t0));
                fflush(stdout);
            }
        } else {
            memcpy(late_ut, st, late_nu * sizeof(int)); memcpy(late_us, ss, late_nu * sizeof(int));
            memcpy(late_tok, stok, late_ntok * sizeof(int));
        }
    }
    memcpy(late_ut, bt, sizeof bt); memcpy(late_us, bs, sizeof bs); memcpy(late_tok, btok, sizeof btok);
    late_build(P);
    printf("FINAL late %s K=%d M=%d BL=%d n=%d best debt-B0 %d F0 %d B0 %d per-pair %.4f\n", who, K, M, BL, n,
           best, hunter_F(P, n), hunter_B(P, n), (double)best / hunter_F(P, n));
    print_stack(P, n);
    fflush(stdout);
}

/* Remove partner pair k (values 2k, 2k+1) from S (size m), relabelling the
 * values above it down by two. */
static void remove_pair(const int *S, int m, int k, int *out) {
    int j = 0;
    for (int i = 0; i < m; i++) {
        int v = S[i];
        if ((v >> 1) == k) continue;
        out[j++] = v > 2 * k + 1 ? v - 2 : v;
    }
}

/* Fixed-size deep search: annealing with large moves (segment transplant,
 * pair relabelling, best re-insertion of a removed pair) besides the usual
 * swap and reversal. */
static void deepen(const char *who, const int *start, int n, long iters, int reinsert_tries) {
    static int cur[MAXN], best[MAXN], Q[MAXN], R[MAXN], T[MAXN], Bk[MAXN];
    memcpy(cur, start, n * sizeof(int));
    int cs = play(who, cur, n) - hunter_B(cur, n), bs = cs;
    memcpy(best, cur, n * sizeof(int));
    printf("start debt-B0 %d F0 %d\n", cs, hunter_F(cur, n));
    time_t t0 = time(NULL);
    for (long it = 0; it < iters; it++) {
        double T0 = 1.5 * pow(0.02, (double)it / (double)(iters > 1 ? iters - 1 : 1));
        memcpy(Q, cur, n * sizeof(int));
        int kind = irand(5);
        int i = irand(n), j = irand(n - 1);
        if (j >= i) j++;
        if (i > j) { int t = i; i = j; j = t; }
        if (kind == 0) { int t = Q[i]; Q[i] = Q[j]; Q[j] = t; }
        else if (kind == 1) { for (int a = i, b = j; a < b; a++, b--) { int t = Q[a]; Q[a] = Q[b]; Q[b] = t; } }
        else if (kind == 2) {             /* transplant segment [i, j) to another place */
            int len = j - i, rest = n - len;
            if (len < 1 || rest < 1) continue;
            int at = irand(rest + 1);
            int k = 0;
            for (int a = 0; a < n; a++) if (a < i || a >= j) R[k++] = Q[a];
            k = 0;
            for (int a = 0; a < at; a++) T[k++] = R[a];
            for (int a = i; a < j; a++) T[k++] = Q[a];
            for (int a = at; a < rest; a++) T[k++] = R[a];
            memcpy(Q, T, n * sizeof(int));
        } else if (kind == 3) {           /* swap the labels of two partner pairs */
            int p1 = irand(n / 2), p2 = irand(n / 2);
            for (int a = 0; a < n; a++) {
                int v = Q[a], pr = v >> 1;
                if (pr == p1) Q[a] = 2 * p2 + (v & 1);
                else if (pr == p2) Q[a] = 2 * p1 + (v & 1);
            }
        } else {                          /* remove a pair, re-insert it at the best of many places */
            int k = irand(n / 2);
            remove_pair(Q, n, k, R);
            int bsc = -1000000;
            for (int t = 0; t < reinsert_tries; t++) {
                int ii = irand(n / 2), a = irand(n), b = irand(n - 1);
                if (b >= a) b++;
                if (a > b) { int x = a; a = b; b = x; }
                insert_pair(R, n - 2, ii, a, b, irand(2), T);
                int sc = play(who, T, n) - hunter_B(T, n);
                if (sc > bsc) { bsc = sc; memcpy(Bk, T, n * sizeof(int)); }
            }
            memcpy(Q, Bk, n * sizeof(int));
        }
        int sc = play(who, Q, n) - hunter_B(Q, n);
        if (sc >= cs || urand() < exp((sc - cs) / T0)) {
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
    printf("FINAL deepen %s n=%d iters=%ld best debt-B0 %d F0 %d per-pair %.4f (%lds)\n", who, n, iters, bs,
           hunter_F(best, n), (double)bs / hunter_F(best, n), (long)(time(NULL) - t0));
    print_stack(best, n);
    fflush(stdout);
}

/* Grow by K pairs per step: each try inserts K pairs at random places. */
static void growk(const char *who, const int *start, int m, int target, int K, int tries) {
    static int S[MAXN], T[MAXN], U[MAXN], B[MAXN];
    memcpy(S, start, m * sizeof(int));
    int cs = play(who, S, m) - hunter_B(S, m);
    time_t t0 = time(NULL);
    while (m + 2 * K <= target) {
        int best = -1000000;
        for (int t = 0; t < tries; t++) {
            memcpy(U, S, m * sizeof(int));
            int mm = m;
            for (int k = 0; k < K; k++) {
                int i = irand(mm / 2 + 1), a = irand(mm + 2), b = irand(mm + 1);
                if (b >= a) b++;
                if (a > b) { int x = a; a = b; b = x; }
                insert_pair(U, mm, i, a, b, irand(2), T);
                mm += 2;
                memcpy(U, T, mm * sizeof(int));
            }
            int sc = play(who, U, mm) - hunter_B(U, mm);
            if (sc > best) { best = sc; memcpy(B, U, mm * sizeof(int)); }
        }
        m += 2 * K;
        memcpy(S, B, m * sizeof(int));
        cs = best;
        printf("n %d debt-B0 %d F0 %d per-pair %.4f (%lds)\n", m, cs, hunter_F(S, m),
               (double)cs / hunter_F(S, m), (long)(time(NULL) - t0));
        if (m % 50 == 0) { printf("stack n=%d ", m); print_stack(S, m); }
        fflush(stdout);
    }
    printf("FINAL growk %s K=%d n=%d debt-B0 %d F0 %d per-pair %.4f\n", who, K, m, cs, hunter_F(S, m),
           (double)cs / hunter_F(S, m));
    print_stack(S, m);
    fflush(stdout);
}

static int read_ints(int argc, char **argv, int from, int *P) {
    int n = 0;
    for (int i = from; i < argc; i++) P[n++] = atoi(argv[i]);
    return n;
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: see source\n"); return 2; }
    static int P[MAXN];
    static Tape tape;
    if (!strcmp(argv[1], "validate")) {
        char line[1 << 16];
        while (fgets(line, sizeof line, stdin)) {
            int n = 0;
            char *t = strtok(line, " \t\r\n,[]");
            while (t) { P[n++] = atoi(t); t = strtok(NULL, " \t\r\n,[]"); }
            if (!n) continue;
            const char *names[6] = { "attach", "phi", "disc", "attach2", "attach3", "look" };
            for (int k = 0; k < 6; k++) {
                int d = k == 0 ? play_attach(P, n, &tape) : k < 3 ? play_phi(P, n, k == 2, &tape)
                      : k == 3 ? play_attach2(P, n, &tape) : k == 4 ? play_attach3(P, n, &tape)
                      : play_look(P, n, &tape);
                printf("%s %d", names[k], d);
                for (int i = 0; i < tape.len; i++) printf(" %d", tape.cut[i]);
                printf("\n");
            }
        }
        return 0;
    }
    if (!strcmp(argv[1], "validate-beam")) {
        beam_width = atoi(argv[2]);
        char line[1 << 16];
        while (fgets(line, sizeof line, stdin)) {
            int n = 0;
            char *t = strtok(line, " \t\r\n,[]");
            while (t) { P[n++] = atoi(t); t = strtok(NULL, " \t\r\n,[]"); }
            if (!n) continue;
            int d = play_beam(P, n, &tape);
            printf("beam %d", d);
            for (int i = 0; i < tape.len; i++) printf(" %d", tape.cut[i]);
            printf("\n");
        }
        return 0;
    }
    if (!strcmp(argv[1], "beamplay")) {
        beam_width = atoi(argv[2]);
        int n = read_ints(argc, argv, 3, P);
        int d = play_beam(P, n, &tape);
        printf("beam width %d n %d debt-B0 %d F0 %d per-pair %.4f\n", beam_width, n, d - hunter_B(P, n),
               hunter_F(P, n), (double)(d - hunter_B(P, n)) / hunter_F(P, n));
        return 0;
    }
    if (!strcmp(argv[1], "rstats")) {        /* rstats K v0 v1 ...: rand3 block-top classes summed over K seeds */
        int K = atoi(argv[2]);
        int n = read_ints(argc, argv, 3, P);
        long sum = 0;
        for (int k = 1; k <= K; k++) sum += play_rand3(P, n, (uint64_t)k, NULL);
        printf("seeds %d pairs %d mean debt %.2f  per seed: one-flip joins %.2f  facing a bottom end %.2f (other side free %.2f)  facing a free value %.2f  attaches %.2f\n",
               K, hunter_F(P, n), (double)sum / K, (double)g_rs_tt / K, (double)g_rs_tb / K, (double)g_rs_tb_free / K,
               (double)g_rs_free / K, (double)g_rs_attach / K);
        return 0;
    }
    if (!strcmp(argv[1], "tape") && (!strncmp(argv[2], "rand3_", 6) || !strncmp(argv[2], "park:rand3_", 11))) {
        /* tape [park:]rand3_SEED v0 ...: debt and cuts */
        int n = read_ints(argc, argv, 3, P);
        static Tape tp;
        int pk = argv[2][0] == 'p';
        rand_park = pk;
        int d = play_rand3(P, n, (uint64_t)atol(argv[2] + (pk ? 11 : 6)), &tp);
        rand_park = 0;
        printf("debt %d batches 0 links 0 cuts", d);
        for (int i = 0; i < tp.len; i++) printf(" %d", tp.cut[i]);
        printf("\n");
        return 0;
    }
    if (!strcmp(argv[1], "tape")) {           /* tape BATCHH v0 v1 ...: debt and the cut lengths */
        int n = read_ints(argc, argv, 3, P);
        static Tape tp;
        int ends = !strncmp(argv[2], "ends", 4), off = ends ? 4 : 5;
        int oh = look_H; look_H = argv[2][off] ? atoi(argv[2] + off) : 8;
        if (ends) look_switch = 1; else look_deep = 5;
        g_batch_moves = g_batch_links = g_switches = 0;
        int d = play_look(P, n, &tp);
        look_H = oh; look_deep = 0; look_switch = 0;
        if (ends) g_batch_moves = g_switches;
        printf("debt %d batches %ld links %ld cuts", d, g_batch_moves, g_batch_links);
        for (int i = 0; i < tp.len; i++) printf(" %d", tp.cut[i]);
        printf("\n");
        return 0;
    }
    if (!strcmp(argv[1], "play")) {
        int n = read_ints(argc, argv, 3, P);
        printf("%d\n", play(argv[2], P, n));
        return 0;
    }
    if (!strcmp(argv[1], "anneal")) {
        int n = atoi(argv[3]);
        long iters = atol(argv[4]);
        rs = 0x9E3779B97F4A7C15ULL * (uint64_t)(atol(argv[5]) + 1);
        for (int i = 0; i < 10; i++) rnd();
        if (argc > 6) {
            int m = read_ints(argc, argv, 6, P);
            if (m != n) { fprintf(stderr, "seed stack has %d values, expected %d\n", m, n); return 2; }
            anneal(argv[2], n, iters, P);
        } else anneal(argv[2], n, iters, NULL);
        return 0;
    }
    if (!strcmp(argv[1], "grow")) {
        /* grow PLAYER TARGET TRIES POLISH SEED v0 v1 ...  (BEAM_WIDTH env sets beam width) */
        if (getenv("BEAM_WIDTH")) beam_width = atoi(getenv("BEAM_WIDTH"));
        int target = atoi(argv[3]), tries = atoi(argv[4]), polish = atoi(argv[5]);
        rs = 0x9E3779B97F4A7C15ULL * (uint64_t)(atol(argv[6]) + 1);
        for (int i = 0; i < 10; i++) rnd();
        static int S[MAXN];
        int m = read_ints(argc, argv, 7, S);
        if (target > MAXN) { fprintf(stderr, "target too large\n"); return 2; }
        if (getenv("GROW_SYM")) grow_sym = 1;     /* insert consecutive values anywhere on the cycle */
        grow(argv[2], S, m, target, tries, polish);
        return 0;
    }
    if (!strcmp(argv[1], "deepen")) {
        /* deepen PLAYER ITERS REINSERT_TRIES SEED v0 v1 ... */
        long iters = atol(argv[3]);
        int rt = atoi(argv[4]);
        rs = 0x9E3779B97F4A7C15ULL * (uint64_t)(atol(argv[5]) + 1);
        for (int i = 0; i < 10; i++) rnd();
        static int S[MAXN];
        int m = read_ints(argc, argv, 6, S);
        deepen(argv[2], S, m, iters, rt);
        return 0;
    }
    if (!strcmp(argv[1], "stuckscan")) {
        /* stuckscan H NB: stacks on stdin; at every attach decision of attach3 print
         * the number of units and free pairs and the bit mask of the patterns of
         * non-losing continuations found (pattern = string of n/b with a leading 1). */
        int H = atoi(argv[2]), NB = atoi(argv[3]);
        char line[1 << 16];
        static St s;
        ss_scan = 1;
        while (fgets(line, sizeof line, stdin)) {
            int n = 0;
            char *t = strtok(line, " \t\r\n,[]");
            while (t) { P[n++] = atoi(t); t = strtok(NULL, " \t\r\n,[]"); }
            if (!n) continue;
            init_state(&s, P, n);
            for (int guard = 0; s.nfree && guard < 20 * n; guard++) {
                Word w = attach3_choose(&s);
                if (is_attach_word(&s, &w)) {
                    int h = short_search(&s, H, NB);
                    printf("pos L %d free %d best %d debt %d pat %s mask %u\n", s.L, s.nfree / 2, h,
                           h ? ss_best_debt : 1, h ? ss_best_pat : "-", ss_patmask);
                }
                apply_word(&s, &w, NULL);
            }
        }
        return 0;
    }
    if (!strcmp(argv[1], "optimal")) {
        /* optimal N: the least Phase-1 debt of any play (unit-boundary flips until no
         * free value is left; debt = flips - nu drop) from every stack of N <= 10
         * pancakes, by value iteration over all N! stacks. Prints the worst stack's
         * value minus B0 and a histogram. */
        int n = atoi(argv[2]);
        if (n > 10) { fprintf(stderr, "optimal: N <= 10\n"); return 2; }
        long fact[12] = {1};
        for (int i = 1; i < 12; i++) fact[i] = fact[i - 1] * i;
        long N = fact[n];
        signed char *V = malloc(N);
        static St s;
        int perm[MAXN];
        for (long r = 0; r < N; r++) V[r] = 100;
        int changed = 1, iter = 0;
        while (changed) {
            changed = 0; iter++;
            for (long r = 0; r < N; r++) {
                long x = r; int used[16] = {0};
                for (int i = 0; i < n; i++) {           /* unrank (Lehmer code) */
                    long f = fact[n - 1 - i]; int d = (int)(x / f); x %= f;
                    for (int v = 0; v < n; v++) if (!used[v] && d-- == 0) { perm[i] = v; used[v] = 1; break; }
                }
                init_state(&s, perm, n);
                if (!s.nfree) { if (V[r] != 0) { V[r] = 0; changed = 1; } continue; }
                int best = V[r], nu0 = s.nu, L = s.L;
                for (int k = 1; k <= L; k++) {
                    int cut = s.ustart[k];
                    flip_units(&s, k);
                    long rk = 0; int u2[16] = {0};
                    for (int i = 0; i < n; i++) {        /* rank */
                        int c = 0;
                        for (int v = 0; v < s.p[i]; v++) if (!u2[v]) c++;
                        rk += c * fact[n - 1 - i]; u2[s.p[i]] = 1;
                    }
                    int val = 1 - (nu0 - s.nu) + V[rk];
                    if (V[rk] < 100 && val < best) best = val;
                    flip_len(&s, cut);
                    decompose(&s);
                }
                if (best < V[r]) { V[r] = best; changed = 1; }
            }
            fprintf(stderr, "iteration %d\n", iter);
        }
        long hist[256] = {0}; int worst = -1000; long wr = 0;
        for (long r = 0; r < N; r++) {
            long x = r; int used[16] = {0};
            for (int i = 0; i < n; i++) {
                long f = fact[n - 1 - i]; int d = (int)(x / f); x %= f;
                for (int v = 0; v < n; v++) if (!used[v] && d-- == 0) { perm[i] = v; used[v] = 1; break; }
            }
            int d = V[r] - hunter_B(perm, n);
            hist[d + 128]++;
            if (d > worst) { worst = d; wr = r; }
        }
        long x = wr; int used[16] = {0};
        for (int i = 0; i < n; i++) {
            long f = fact[n - 1 - i]; int d = (int)(x / f); x %= f;
            for (int v = 0; v < n; v++) if (!used[v] && d-- == 0) { perm[i] = v; used[v] = 1; break; }
        }
        if (argc > 3) {                          /* optimal N FILE: also write V, one byte per rank */
            FILE *fo = fopen(argv[3], "wb");
            if (fo) { fwrite(V, 1, N, fo); fclose(fo); }
        }
        printf("optimal n=%d stacks %ld max debt-B0 %d at", n, N, worst);
        for (int i = 0; i < n; i++) printf(" %d", perm[i]);
        printf("\nhistogram");
        for (int i = 0; i < 256; i++) if (hist[i]) printf(" %d:%ld", i - 128, hist[i]);
        printf("\n");
        free(V);
        return 0;
    }
    if (!strcmp(argv[1], "joint")) {
        /* joint PLAYER N: over every stack of N pancakes with top value 0 or 1, the joint
         * histogram of (debt - B0 under the first matching, scaled second-matching debt - B0) */
        const char *who = argv[2];
        int n = atoi(argv[3]);
        static long H[64][64];
        int rest[MAXN], Q[MAXN];
        for (int first = 0; first <= 1; first++) {
            int m = 0;
            for (int v = 0; v < n; v++) if (v != first) rest[m++] = v;
            for (;;) {
                P[0] = first;
                for (int i = 0; i < m; i++) P[i + 1] = rest[i];
                int B0 = hunter_B(P, n);
                int a = play(who, P, n) - B0;
                for (int i = 0; i < n; i++) Q[i] = (P[i] + 1) % n;
                int m2 = hunter_nu2(Q, n) + 2 * play(who, Q, n) - hunter_nu2(P, n);
                int b = (m2 >= 0 ? (m2 + 1) / 2 : -((-m2) / 2)) - B0;
                H[a + 32][b + 32]++;
                int i = m - 2;                       /* next permutation of rest */
                while (i >= 0 && rest[i] > rest[i + 1]) i--;
                if (i < 0) break;
                int j = m - 1;
                while (rest[j] < rest[i]) j--;
                int t = rest[i]; rest[i] = rest[j]; rest[j] = t;
                for (int l = i + 1, r = m - 1; l < r; l++, r--) { t = rest[l]; rest[l] = rest[r]; rest[r] = t; }
            }
        }
        for (int a = 0; a < 64; a++) for (int b = 0; b < 64; b++)
            if (H[a][b]) printf("%d %d %ld\n", a - 32, b - 32, H[a][b]);
        return 0;
    }
    if (!strcmp(argv[1], "exhaust")) {
        /* exhaust PLAYER N [FIRST [SECOND]]: debt minus B0 of PLAYER on every stack of N
         * pancakes whose top value is FIRST (0 or 1; both by default) and, if given, whose
         * second value is SECOND. Shifting every value by 2 changes no decision of the
         * explicit players, so FIRST in {0, 1} covers all stacks. */
        const char *who = argv[2];
        int n = atoi(argv[3]), lo = 0, hi = 1, second = -1;
        if (argc > 4) lo = hi = atoi(argv[4]);
        if (argc > 5) second = atoi(argv[5]);
        long count = 0, hist[64] = {0};
        int best = -1000000, arg[MAXN];
        for (int first = lo; first <= hi; first++) {
            int rest[MAXN], m = 0, head = second >= 0 ? 2 : 1;
            if (second == first) break;
            for (int v = 0; v < n; v++) if (v != first && v != second) rest[m++] = v;
            for (;;) {
                P[0] = first;
                if (second >= 0) P[1] = second;
                for (int i = 0; i < m; i++) P[i + head] = rest[i];
                int d = play(who, P, n) - hunter_B(P, n);
                count++;
                hist[d < -31 ? 0 : d > 31 ? 63 : d + 32]++;
                if (d > best) { best = d; memcpy(arg, P, n * sizeof(int)); }
                int i = m - 2;                       /* next permutation of rest */
                while (i >= 0 && rest[i] > rest[i + 1]) i--;
                if (i < 0) break;
                int j = m - 1;
                while (rest[j] < rest[i]) j--;
                int t = rest[i]; rest[i] = rest[j]; rest[j] = t;
                for (int a = i + 1, b = m - 1; a < b; a++, b--) { t = rest[a]; rest[a] = rest[b]; rest[b] = t; }
            }
        }
        printf("exhaust %s n=%d stacks %ld max debt-B0 %d at", who, n, count, best);
        for (int i = 0; i < n; i++) printf(" %d", arg[i]);
        printf("\nhistogram");
        for (int i = 0; i < 64; i++) if (hist[i]) printf(" %d:%ld", i - 32, hist[i]);
        printf("\n");
        return 0;
    }
    if (!strcmp(argv[1], "late")) {
        /* late PLAYER K M BL ITERS SEED */
        rs = 0x9E3779B97F4A7C15ULL * (uint64_t)(atol(argv[7]) + 1);
        for (int i = 0; i < 10; i++) rnd();
        anneal_late(argv[2], atoi(argv[3]), atoi(argv[4]), atoi(argv[5]), atol(argv[6]));
        return 0;
    }
    if (!strcmp(argv[1], "growk")) {
        /* growk PLAYER TARGET K TRIES SEED v0 v1 ... */
        int target = atoi(argv[3]), K = atoi(argv[4]), tries = atoi(argv[5]);
        rs = 0x9E3779B97F4A7C15ULL * (uint64_t)(atol(argv[6]) + 1);
        for (int i = 0; i < 10; i++) rnd();
        static int S[MAXN];
        int m = read_ints(argc, argv, 7, S);
        growk(argv[2], S, m, target, K, tries);
        return 0;
    }
    if (!strcmp(argv[1], "cells")) {
        int K = atoi(argv[3]);
        long iters = atol(argv[4]);
        rs = 0x9E3779B97F4A7C15ULL * (uint64_t)(atol(argv[5]) + 1);
        for (int i = 0; i < 10; i++) rnd();
        static int S[MAXN];
        int m = read_ints(argc, argv, 6, S);
        if (m % 2 || K * m > MAXN) { fprintf(stderr, "bad cell size\n"); return 2; }
        anneal_cells(argv[2], S, m, K, iters);
        return 0;
    }
    if (!strcmp(argv[1], "compose")) {
        int K = atoi(argv[3]);
        static int S[MAXN];
        int m = read_ints(argc, argv, 4, S);
        for (int k = 1; k <= K; k++) {
            int n = k * m;
            for (int c = 0; c < k; c++)
                for (int i = 0; i < m; i++) P[c * m + i] = S[i] + c * m;
            int d = play(argv[2], P, n) - hunter_B(P, n);
            printf("copies %d n %d F0 %d debt-B0 %d per-pair %.4f\n", k, n, hunter_F(P, n), d,
                   (double)d / hunter_F(P, n));
            fflush(stdout);
        }
        return 0;
    }
    if (!strcmp(argv[1], "bench")) {
        int n = atoi(argv[3]), count = atoi(argv[4]);
        rs = 0x9E3779B97F4A7C15ULL * (uint64_t)(atol(argv[5]) + 1);
        clock_t c0 = clock();
        long tot = 0, F = 0;
        for (int t = 0; t < count; t++) {
            for (int i = 0; i < n; i++) P[i] = i;
            shuffle(P, n);
            tot += play(argv[2], P, n) - hunter_B(P, n);
            F += hunter_F(P, n);
        }
        printf("%s n=%d: %.3fs per play, mean debt per pair %.4f\n", argv[2], n,
               (double)(clock() - c0) / CLOCKS_PER_SEC / count, (double)tot / F);
        return 0;
    }
    fprintf(stderr, "unknown command\n");
    return 2;
}
