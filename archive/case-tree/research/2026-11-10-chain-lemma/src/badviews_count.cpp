// badviews.cpp with one addition: it counts the cases that differ in what the player has seen
// (a hash of every value lookup and every neighbour observed by the chain exploration), to measure how
// much of the search is duplication from committing to positions early.
//
// Open-world enumeration of "bad views".
//
// Setting. A stack tau with a single pancake y on top; every pancake the search ever looks at is a
// single (no two stack neighbours are consecutive values), and has both value neighbours. One place in
// the stack may hold "dirt" (BOT): if a flip would bring it to the top, that line of play is dead.
// A chain is a sequence of flips each of which creates an adjacency and cuts none (a glue).
// Published units: single+single glue +1, single+block +7, block+block +13.
//
// The program plays an adversary game. The stack is revealed lazily:
//   value query  (x, dir)        : where is the value neighbour x+dir?  -> a tracked pancake, or a fresh one
//                                  placed in one of the open gaps of the tracked sequence;
//   neighbour query (gap, side)  : what lies next to a tracked pancake across an open gap?
//                                  -> the next tracked pancake (gap is tight), a fresh pancake, or BOT.
// The player explores every chain from the top. If some chain reaches U units using known facts only, the
// player wins on that branch. If every chain is dead with fewer than U units, the branch is a bad view.
// Every answer set is exhaustive, so "no bad view" proves: every such stack has a chain worth >= U.
//
// Usage: badviews U [maxprint] [nobot]
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <algorithm>
#include <unordered_set>
#include <cstdint>
using namespace std;

static const int MAXE = 96;
static int U = 12;
static bool allowBot = true;

struct K {
    int m = 0;                 // number of tracked pancakes (ids 0..m-1); id 0 is the top y
    int bot = -1;              // id of BOT, or -1
    vector<signed char> seq;   // initial order, top first
    vector<char> tight;        // tight[i]: gap between seq[i] and seq[i+1] is tight (no hidden pancake); last entry false
    signed char succ[MAXE], pred[MAXE];
    K() { memset(succ, -1, sizeof succ); memset(pred, -1, sizeof pred); }
};

struct Query { int kind; int a, b; };   // kind 1: value (x=a, dir=b); kind 2: neighbour (gap index a in seq, fromLower=b)

static inline bool linked(const K &k, int x, int y) { return k.succ[x] == y || k.pred[x] == y; }

// ---------- chain exploration on the known part ----------
struct Sim {
    const K *k;
    vector<signed char> cur;   // current order
    vector<short> gid;         // gid[i]: gap below cur[i]: -1 tight (known adjacent), else initial gap index (open)
    bool havePending = false; Query pending;
    long nodes = 0;
    int best = 0;
    uint64_t h = 1469598103934665603ULL;      // hash of everything the player has seen so far
    void obs(int a, int b, int c) { h ^= (uint64_t)(a * 10007 + b * 101 + c + 7); h *= 1099511628211ULL; }
};

static bool chainDFS(Sim &s, int units) {
    const K &k = *s.k; s.nodes++;
    if (units > s.best) s.best = units;
    if (units >= U) return true;
    int n = (int)s.cur.size();
    int x = s.cur[0];
    int te = 0;
    while (te + 1 < n && s.gid[te] == -1 && linked(k, s.cur[te], s.cur[te + 1])) te++;
    int dirs[2], nd = 0;
    if (te == 0) { dirs[0] = +1; dirs[1] = -1; nd = 2; }
    else { dirs[0] = (k.succ[x] == s.cur[1]) ? -1 : +1; nd = 1; }
    for (int di = 0; di < nd; di++) {
        int dir = dirs[di];
        int w = dir > 0 ? k.succ[x] : k.pred[x];
        if (w < 0) { s.obs(1, x, dir + 5); if (!s.havePending) { s.havePending = true; s.pending = {1, x, dir}; } continue; }
        s.obs(2, x * 3 + dir, w);
        int pos = -1; for (int i = te + 1; i < n; i++) if (s.cur[i] == w) { pos = i; break; }
        if (pos < 0) continue;                                   // cannot happen (w outside the top block)
        if (s.gid[pos - 1] != -1) {                              // what is directly above w is not known yet
            int g = s.gid[pos - 1];
            // is w the lower or the upper pancake of that initial gap?
            int fromLower = (k.seq[g + 1] == w) ? 1 : 0;
            s.obs(3, w, units); if (!s.havePending) { s.havePending = true; s.pending = {2, g, fromLower}; }
            continue;
        }
        int a = s.cur[pos - 1];
        s.obs(4, w, a);
        if (a == k.bot) continue;                                // would bring dirt to the top
        if (linked(k, a, w)) continue;                           // w is not the upper end of its block
        bool wsingle = !(pos + 1 < n && s.gid[pos] == -1 && linked(k, w, s.cur[pos + 1]));
        int gain = (te == 0 && wsingle) ? 1 : ((te == 0 || wsingle) ? 7 : 13);
        // flip the prefix above w
        vector<signed char> savc(s.cur.begin(), s.cur.begin() + pos); vector<short> savg(s.gid.begin(), s.gid.begin() + pos);
        for (int i = 0; i < pos; i++) s.cur[i] = savc[pos - 1 - i];
        for (int i = 0; i + 1 < pos; i++) s.gid[i] = savg[pos - 2 - i];
        s.gid[pos - 1] = -1;
        bool win = chainDFS(s, units + gain);
        for (int i = 0; i < pos; i++) { s.cur[i] = savc[i]; s.gid[i] = savg[i]; }
        if (win) return true;
        s.obs(5, 0, 0);
    }
    return false;
}

// ---------- adversary answers ----------
static bool reaches(const K &k, int from, int to) {          // following succ from 'from', do we reach 'to'?
    for (int x = from; x >= 0; x = k.succ[x]) if (x == to) return true;
    return false;
}
static int idx(const K &k, int e) { for (int i = 0; i < (int)k.seq.size(); i++) if (k.seq[i] == e) return i; return -1; }
static bool tightNeighbours(const K &k, int a, int b) {
    int i = idx(k, a), j = idx(k, b);
    if (i + 1 == j) return k.tight[i]; if (j + 1 == i) return k.tight[j]; return false;
}

static std::unordered_set<uint64_t> seen;
static long nodeCount = 0, winLeaves = 0, badLeaves = 0, maxElems = 0, maxDepth = 0;
static int maxPrint = 20;

static void printK(const K &k, int best) {
    printf("BAD VIEW (best chain %d, %d pancakes): ", best, k.m - (k.bot >= 0));
    // assign integer values along value chains
    vector<int> val(k.m, 0), done(k.m, 0); int base = 0;
    for (int e = 0; e < k.m; e++) if (e != k.bot && k.pred[e] < 0) { int v = base; for (int x = e; x >= 0; x = k.succ[x]) { val[x] = v++; done[x] = 1; } base = v + 9; }
    for (int i = 0; i < (int)k.seq.size(); i++) {
        int e = k.seq[i];
        if (e == k.bot) printf("#"); else printf("%d", val[e]);
        printf("%s", i + 1 < (int)k.seq.size() ? (k.tight[i] ? " " : " .. ") : " ..\n");
    }
}

static void solve(K &k, int depth) {
    nodeCount++; if (depth > maxDepth) maxDepth = depth; if (k.m > maxElems) maxElems = k.m;
    if (k.m >= MAXE - 2) { fprintf(stderr, "too many pancakes\n"); exit(2); }
    Sim s; s.k = &k; s.cur = k.seq; s.gid.resize(k.seq.size());
    for (int i = 0; i < (int)k.seq.size(); i++) s.gid[i] = k.tight[i] ? -1 : i;
    bool w0 = chainDFS(s, 0); seen.insert(s.h ^ (w0 ? 0x9E3779B97F4A7C15ULL : 0));
    if (w0) { winLeaves++; return; }
    if (!s.havePending) { badLeaves++; if (badLeaves <= maxPrint) printK(k, s.best); return; }
    Query q = s.pending;
    if (q.kind == 1) {
        int x = q.a, dir = q.b;
        // (a) a tracked pancake
        for (int w = 0; w < k.m; w++) {
            if (w == x || w == k.bot) continue;
            if (dir > 0) { if (k.pred[w] >= 0 || reaches(k, w, x)) continue; }
            else { if (k.succ[w] >= 0 || reaches(k, x, w)) continue; }
            if (tightNeighbours(k, x, w)) continue;
            if (k.bot >= 0) {                                     // the pancake under the dirt was directly below y before the restart
                int wb = k.seq[idx(k, k.bot) + 1];
                if ((x == 0 && w == wb) || (w == 0 && x == wb)) continue;
            }
            K c = k; if (dir > 0) { c.succ[x] = w; c.pred[w] = x; } else { c.pred[x] = w; c.succ[w] = x; }
            solve(c, depth + 1);
        }
        // (b) a fresh pancake in an open gap
        for (int g = 0; g < (int)k.seq.size(); g++) {
            if (k.tight[g]) continue;
            K c = k; int v = c.m++;
            c.seq.insert(c.seq.begin() + g + 1, (signed char)v); c.tight.insert(c.tight.begin() + g + 1, 0);
            if (dir > 0) { c.succ[x] = v; c.pred[v] = x; } else { c.pred[x] = v; c.succ[v] = x; }
            solve(c, depth + 1);
        }
    } else {
        int g = q.a, fromLower = q.b; bool bottom = (g + 1 == (int)k.seq.size());
        // (a) the gap is tight
        if (!bottom && !linked(k, k.seq[g], k.seq[g + 1]) && k.seq[g] != k.bot && k.seq[g + 1] != k.bot) {   // nothing tracked touches the dirt from above
            K c = k; c.tight[g] = 1; solve(c, depth + 1);
        }
        // (b) a fresh pancake next to the asking side
        {
            K c = k; int v = c.m++;
            c.seq.insert(c.seq.begin() + g + 1, (signed char)v);
            if (fromLower) { c.tight[g] = 0; c.tight.insert(c.tight.begin() + g + 1, 1); }
            else { c.tight[g] = 1; c.tight.insert(c.tight.begin() + g + 1, 0); }
            solve(c, depth + 1);
        }
        // (c) dirt directly above the lower pancake
        if (allowBot && fromLower && k.bot < 0 && !linked(k, 0, k.seq[g + 1])) {
            K c = k; int v = c.m++; c.bot = v;
            c.seq.insert(c.seq.begin() + g + 1, (signed char)v);
            c.tight[g] = 0; c.tight.insert(c.tight.begin() + g + 1, 1);
            solve(c, depth + 1);
        }
    }
}

int main(int argc, char **argv) {
    if (argc > 1) U = atoi(argv[1]);
    if (argc > 2) maxPrint = atoi(argv[2]);
    if (argc > 3) allowBot = false;
    K k; k.m = 1; k.seq.push_back(0); k.tight.push_back(0);
    solve(k, 0);
    printf("distinct observation logs=%zu\n", seen.size());
    printf("U=%d nodes=%ld win leaves=%ld bad views=%ld max pancakes=%ld max depth=%ld\n", U, nodeCount, winLeaves, badLeaves, maxElems, maxDepth);
    return badLeaves ? 1 : 0;
}
