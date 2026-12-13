// Public checked solver, independent replay and representation invariants.
#define PANCAKE_QUICK_TABLES
#include "quick.hpp"
#include "checkpoint.hpp"
#include <cstdio>
#include <numeric>
#include <random>
#include <string>

namespace {
namespace q = pancake::quick;
using Vec = std::vector<int>;
std::mt19937_64 rng(0x9a478b31);

void check(bool ok, const char *message) {
    if (!ok) {
        std::fprintf(stderr, "Quick solver failed: %s\n", message);
        std::abort();
    }
}

// Independently recompute the beam's direct-move score on a materialized
// permutation, including pending reversals, the plate and missing neighbors.
void lookahead() {
    for (int n : {2, 3, 7, 9, 16, 128, 255, 256, 512}) {
        Vec x(n + 1), inverse(n + 1);
        std::iota(x.begin(), x.end(), 0);
        for (int r = 0; r < 20; ++r) {
            std::shuffle(x.begin(), x.begin() + n, rng);
            for (int i = 0; i <= n; ++i)
                inverse[x[i]] = i;
            int cuts[5]{};
            Vec a = x;
            for (int stage = 0; stage < 5; ++stage) {
                if (stage) {
                    int k = cuts[stage - 1] = 2 + int(rng() % (n - 1));
                    std::reverse(a.begin(), a.begin() + k);
                }
                pancake::search::Access<int, 5> f{x.data(), inverse.data(), cuts, stage};
                for (int y : {a[0] - 1, a[0] + 1})
                    if (y >= 0) {
                        int k = f.b(y), rank = f.outside(a[0], y, n);
                        if (k >= 2) {
                            check((rank == k - 1) == (std::abs(a[k - 1] - y) == 1),
                                  "blocked contact");
                            if (k < n)
                                check((rank == k + 1) == (std::abs(a[k + 1] - y) == 1),
                                      "trailing contact");
                        }
                    }
                for (int k = 2; k <= n; ++k) {
                    std::reverse(a.begin(), a.begin() + k);
                    int hits = 0;
                    for (int i = 2; i <= n; ++i)
                        hits += std::abs(a[0] - a[i]) == 1 && std::abs(a[i - 1] - a[i]) != 1;
                    std::reverse(a.begin(), a.begin() + k);
                    check(f.next(k, n, 1, 1) == hits, "views");
                    check(f.next(k, n, 96, -12) == (hits == 0   ? 0
                                                    : hits == 1 ? 96
                                                                : 84),
                          "beam reward");
                    check(f.next(k, n, 132, 0) == (hits ? 132 : 0), "orbit reward");
                }
            }
        }
    }
}

void inputTests() {
    int a[4]{0, 1, 1, 3}, out[8]{}, source = -1;
    check(pancake_quick(nullptr, 0, nullptr, 0, &source) == 0 && source == ALREADY_SORTED, "empty");
    check(pancake_quick(a, 1, nullptr, 0, nullptr) == 0, "singleton");
    check(pancake_quick(nullptr, 1, out, 1, nullptr) == PANCAKE_INVALID, "null input");
    check(pancake_quick(a, 2, nullptr, 1, nullptr) == PANCAKE_INVALID, "null output");
    check(pancake_quick(a, 4, out, 3, nullptr) == PANCAKE_RANGE, "short buffer");
    check(pancake_quick(a, 4, out, 4, nullptr) == PANCAKE_INVALID, "duplicate");
    a[2] = -1;
    check(pancake_quick(a, 4, out, 4, nullptr) == PANCAKE_INVALID, "negative label");
    a[2] = 4;
    check(pancake_quick(a, 4, out, 4, nullptr) == PANCAKE_INVALID, "out of range");
    check(pancake_quick(a, pancake::scale::scaleLimit + 1, out, 8, nullptr) == PANCAKE_RANGE,
          "over limit");
    check(pancake_quick(a, -1, out, 8, nullptr) == PANCAKE_RANGE, "negative size");
    check(pancake_array(nullptr, 0, nullptr, 0, nullptr) == 0, "array empty");
    check(pancake_array(a, 4, out, 3, nullptr) == PANCAKE_RANGE, "array short buffer");
    check(pancake_array(a, 4, out, 4, nullptr) == PANCAKE_INVALID, "array invalid label");
}

void suffixChecks() {
    for (int n = 0; n <= 130; ++n) {
        Vec p(n), out(2 * n + 1);
        std::iota(p.begin(), p.end(), 0);
        check(pancake::scale::cap(n) == pancake::scale::formula(n), "cached cap");
        check(q::activePrefix(p.data(), n) == 0, "identity prefix");
        for (int i = 0; i < n; ++i) {
            for (int v : {INT32_MIN, INT32_MAX, n, -1, (i + 1) % n}) {
                if (v == i)
                    continue;
                p[i] = v;
                check(q::activePrefix(p.data(), n) == i + 1, "prefix mismatch");
                int k = pancake_quick(p.data(), n, out.data(), 2 * n, nullptr);
                check(k == PANCAKE_INVALID, "damaged identity");
                p[i] = i;
            }
        }
    }
}

void exhaustive(int through) {
    for (int n = 0; n <= through; ++n) {
        Vec x(n);
        std::iota(x.begin(), x.end(), 0);
        const int cap = pancake_scale_cap(n);
        int w[32], reference[32], p[12], maxK = 0;
        long long checks = 0, sum = 0;
        do {
            w[cap] = -123;
            int k = pancake_quick(x.data(), n, w, cap, nullptr);
            check(k >= 0 && k <= cap && w[cap] == -123, "small cap");
            std::copy(x.begin(), x.end(), p);
            for (int j = 0; j < k; ++j) {
                check(2 <= w[j] && w[j] <= n, "small cut");
                std::reverse(p, p + w[j]);
            }
            for (int j = 0; j < n; ++j)
                check(p[j] == j, "small replay");
            if (n <= 9)
                check(pancake::tables::exact(x.data(), n, reference, cap) == k, "small optimum");
            maxK = std::max(maxK, k);
            ++checks;
            sum += k;
        } while (std::next_permutation(x.begin(), x.end()));
        std::printf("quick n=%d checked=%lld max=%d sum=%lld\n", n, checks, maxK, sum);
        std::fflush(stdout);
    }
}

template <class View> void runView(View &s, const Vec &x, int gaps, Vec &w, Vec &ref) {
    int n = int(x.size());
    int k = q::joins(s, gaps, w.data(), 3 * n);
    check(k == int(ref.size()) && std::equal(ref.begin(), ref.end(), w.begin()),
          "view disagreement");
}

void compareViews(const Vec &x) {
    int n = int(x.size()), g = q::countGaps(x.data(), n);
    Vec a(3 * n + 1), b(3 * n + 1);
    q::Dense dense(x.data(), n);
    int k = q::joins(dense, g, a.data(), 3 * n);
    check(k >= 0 && pancake_check(x.data(), n, a.data(), k), "dense replay");
    a.resize(k);
    int source = -1;
    int j = q::candidate(x.data(), n, g, b.data(), 3 * n, source, true);
    check(j == k && std::equal(a.begin(), a.end(), b.begin()), "direct optimization");
    q::Indexed seq(x.data(), n);
    runView(seq, x, g, b, a);
    q::IndexedT<q::Layers, true> large(x.data(), n);
    large.allowance = int(rng() % 16);
    runView(large, x, g, b, a);
    if (g <= q::packedRunLimit) {
        q::PackedRuns packed(x.data(), n);
        runView(packed, x, g, b, a);
    }
    if (g <= q::sparseLimit) {
        q::Sparse sparse(x.data(), n);
        runView(sparse, x, g, b, a);
    }
    q::Dense ref(x.data(), n);
    q::Indexed seq2(x.data(), n);
    q::IndexedT<q::Layers, true> layers(x.data(), n);
    a.resize(3 * n + 1);
    k = q::joins<true>(ref, g, a.data(), 3 * n);
    check(k >= 0 && pancake_check(x.data(), n, a.data(), k), "nearer target replay");
    auto checkNear = [&](auto &s) {
        int count = q::joins<true>(s, g, b.data(), 3 * n);
        check(count == k && std::equal(a.begin(), a.begin() + k, b.begin()), "nearest ranks");
    };
    checkNear(seq2);
    checkNear(layers);
}

void sample(const Vec &x) {
    int n = int(x.size()), cap = pancake_scale_cap(n);
    Vec w(cap + 1, -1);
    int source = -1;
    int k = pancake_quick(x.data(), n, w.data(), cap, &source);
    check(w.back() == -1, "guard slot");
    if (k < 0 || k > cap) {
        int route = -1;
        int raw = q::propose(x.data(), n, w.data(), cap, route);
        std::fprintf(stderr, "n=%d cap=%d result=%d raw=%d route=%d input", n, cap, k, raw, route);
        for (int i = 0; i < std::min(40, n); ++i)
            std::fprintf(stderr, " %d", x[i]);
        std::fprintf(stderr, "\n");
    }
    check(k >= 0 && k <= cap, "count");
    check(n <= 4096 ? pancake_check(x.data(), n, w.data(), k)
                    : pancake_scale_check(x.data(), n, w.data(), k),
          "independent replay");
    if (n <= 8192) {
        Vec alt(cap + 1, -1);
        int tag = -1;
        int j = pancake_array(x.data(), n, alt.data(), cap, &tag);
        check(j >= 0 && j <= cap && alt.back() == -1, "array guard");
        if (tag == QUICK_NEAR || tag == QUICK_SPLIT)
            check(pancake_scale_check(x.data(), n, alt.data(), j), "array cross-check");
        else
            check(j == k && tag == source && std::equal(w.begin(), w.begin() + k, alt.begin()),
                  "array changed non-stride proposal");
    }
    if (k) {
        check(!q::verify(x.data(), n, w.data(), k - 1), "truncated");
        int j = int(rng() % k);
        for (int z : {-1, 0, 1, n + 1}) {
            w[j] = z;
            check(!q::verify(x.data(), n, w.data(), k), "illegal turn");
        }
    }
}

void packedRunChecks() {
    // Random run lengths exercise duplicate singleton endpoints. Include
    // both sides of the capacity, the 16-bit sentinel and the dense cutoff.
    std::mt19937 local(18963);
    for (int n : {257, 512, 1500, 2303, 2304, 2305, 3072, 3074, 4095, 8192, 65534, 65535, 65536}) {
        for (int width : {0, 2, 3, 8, 64}) {
            if (n > 8192 && width != 64)
                continue;
            std::vector<std::pair<int, int>> groups;
            for (int i = 0; i < n;) {
                int j = std::min(n, i + (width ? width : 1 + int(local() % 5)));
                groups.emplace_back(i, j);
                i = j;
            }
            std::shuffle(groups.begin(), groups.end(), local);
            Vec x;
            for (auto [a, b] : groups) {
                bool reversed = local() & 1;
                for (int i = a; i < b; ++i)
                    x.push_back(reversed ? b - 1 - (i - a) : i);
            }
            sample(x);
            int g = q::countGaps(x.data(), n);
            if (g <= q::packedRunLimit && n < UINT16_MAX) {
                Vec ref(3 * n), actual(3 * n);
                q::Indexed seq(x.data(), n);
                int k = q::joins(seq, g, ref.data(), 3 * n);
                check(k >= 0, "indexed reference");
                ref.resize(k);
                q::PackedRuns runs(x.data(), n);
                runView(runs, x, g, actual, ref);
            }
        }
    }
    for (int g : {q::packedRunLimit - 1, q::packedRunLimit, q::packedRunLimit + 1}) {
        Vec x(2 * g);
        for (int i = 0; i < g; ++i) {
            x[2 * i] = 2 * i + 1;
            x[2 * i + 1] = 2 * i;
        }
        check(q::countGaps(x.data(), 2 * g) == g, "run count boundary");
        sample(x);
    }
}

void randomTurns(int n) {
    Vec x(n), word;
    std::iota(x.begin(), x.end(), 0);
    std::shuffle(x.begin(), x.end(), rng);
    q::Pieces seq(x.data(), n, 13);
    q::Layers second(x.data(), n, 67, 32);
    int moves = std::min(n * 3, 5000);
    for (int j = 0; j < moves; ++j) {
        int k = 2 + int(rng() % (n - 1));
        int cut = j & 1 ? seq.through(x[k - 1]) : seq.prior(k == n ? n : x[k]);
        check(cut == k, "cut by endpoint");
        int other = j & 1 ? second.through(x[k - 1]) : second.prior(k == n ? n : x[k]);
        check(other == k, "layered cut by endpoint");
        std::reverse(x.begin(), x.begin() + k);
        check(seq.top() == x[0] && seq.locate(n) == n, "top and plate");
        check(seq.label(1) == x[1] && second.label(1) == x[1], "second label");
        check(second.top() == x[0] && second.locate(n) == n && second.label(n) == n,
              "layered plate");
        for (int test = 0; test < 4; ++test) {
            int i = int(rng() % n);
            check(seq.locate(x[i]) == i && seq.label(i) == x[i], "rank");
            check(second.locate(x[i]) == i && second.label(i) == x[i], "layered rank");
            if (i)
                check(second.front(x[i]) == x[i - 1], "layered previous");
            check(second.back(x[i]) == (i == n - 1 ? n : x[i + 1]), "layered next");
            if (i)
                check(seq.front(x[i]) == x[i - 1], "previous");
            check(seq.back(x[i]) == (i == n - 1 ? n : x[i + 1]), "next");
        }
    }
    std::iota(x.begin(), x.end(), 0);
    for (int j = 0; j < moves; ++j) {
        int k = 2 + int(rng() % (n - 1));
        word.push_back(k);
        std::reverse(x.begin(), x.begin() + k);
    }
    std::reverse(word.begin(), word.end());
    q::Batch b(x.data(), n, 7);
    for (int k : word)
        b.flip(k);
    check(b.sorted(), "forced rebuilds");
    check(q::Composer{}.replay(x.data(), n, word.data(), moves), "composed replay");
    check(!q::Composer{}.replay(x.data(), n, word.data(), moves - 1), "short composed replay");
    check(q::verify(x.data(), n, word.data(), moves), "valid random word");
    word[rng() % moves] = n + 1;
    check(!q::verify(x.data(), n, word.data(), moves), "invalid random word");
}

void nearStrides(bool full) {
    // This shifted stride with one transposition used to exhaust both
    // greedy directions and the inverse before falling back to sprint.
    Vec p(2304);
    for (int i = 0; i < 2304; ++i)
        p[i] = (2222 + i * 1153) % 2304;
    std::swap(p[31], p[1351]);
    int cap = pancake_scale_cap(2304), source;
    Vec w(cap);
    int k = pancake_quick(p.data(), 2304, w.data(), cap, &source);
    check(k == 2314 && source == QUICK_REPAIR, "shifted stride regression");
    check(pancake_check(p.data(), 2304, w.data(), k), "shifted stride replay");
    // A long cycle and disjoint swaps both need more than the original
    // six misplaced labels. Exercise prefix and interior transpositions.
    for (int step : {1151, 1153}) {
        for (int i = 0; i < 2304; ++i)
            p[i] = (1217 + i * step) % 2304;
        std::rotate(p.begin(), p.begin() + 1, p.begin() + 37);
        std::swap(p[248], p[331]);
        std::swap(p[644], p[1995]);
        k = pancake_quick(p.data(), 2304, w.data(), cap, &source);
        check(k > 0 && k <= 2304 + 4 + 38 * 6 && source == QUICK_REPAIR, "long-cycle repair");
        check(pancake_check(p.data(), 2304, w.data(), k), "long-cycle replay");
    }
    std::mt19937 local(137);
    for (int n : {40, 64, 100, 256, 2304, 4096}) {
        p.resize(n);
        cap = pancake_scale_cap(n);
        w.resize(cap);
        for (int d : {n / 2 - 1, n / 2 + 1}) {
            for (int j = 0; j < (full ? 200 : 20); ++j) {
                int offset = int(local() % n);
                for (int i = 0; i < n; ++i)
                    p[i] = (offset + i * d) % n;
                for (int r = 0; r < 3; ++r)
                    std::swap(p[local() % n], p[local() % n]);
                k = pancake_quick(p.data(), n, w.data(), cap, &source);
                check(k >= 0 && k <= n + 22 && k <= cap, "three-swap stride");
                check(q::Composer{}.replay(p.data(), n, w.data(), k), "three-swap replay");
            }
        }
    }
}

int64_t exchanges(const Vec &w, int k) {
    int64_t total = 0;
    for (int i = 0; i < k; ++i)
        total += w[i] / 2;
    return total;
}

void splitStrides(bool full) {
    std::mt19937 local(711803);
    auto run = [&](int n, int d, int shift, int suffix, int swaps) {
        const int size = n + suffix;
        const int cap = pancake_scale_cap(size);
        Vec p(size), w(cap + 1, -1), baseline(cap + 1, -1);
        std::iota(p.begin(), p.end(), 0);
        for (int i = 0; i < n; ++i)
            p[i] = int((shift + int64_t(i) * d) % n);
        for (int r = 0; r < swaps; ++r)
            std::swap(p[local() % n], p[local() % n]);
        Vec copy(p);
        int source = -1;
        const int k = pancake_array(p.data(), size, w.data(), cap, &source);
        check(k > 0 && k <= cap && w.back() == -1, "array cap");
        check(p == copy, "array modified the input");
        check((source == QUICK_SPLIT) == (n > 256), "array dispatch");
        check(pancake_scale_check(p.data(), size, w.data(), k), "array independent replay");
        const int orig = pancake_quick(p.data(), size, baseline.data(), cap, nullptr);
        check(orig >= 0 && baseline.back() == -1, "array reference");
        if (n <= 256)
            check(k == orig && std::equal(w.begin(), w.begin() + k, baseline.begin()),
                  "small stride changed");
        else
            check(exchanges(w, k) < exchanges(baseline, orig), "array movement");
        if (n == 4096 && d == 2049 && shift == 0 && !swaps) {
            check(orig == 4097 && exchanges(baseline, orig) == 5242880, "exact accounting");
            check(k == 4247 && exchanges(w, k) == 372736, "split accounting");
        }
        if (size <= 4096) {
            for (int i = 0; i < k; ++i) {
                check(2 <= w[i] && w[i] <= n, "array legality and suffix");
                std::reverse(copy.begin(), copy.begin() + w[i]);
            }
            check(std::is_sorted(copy.begin(), copy.end()), "array literal replay");
            if (n > 256 && !shift && !swaps) {
                int tight = q::stride(p.data(), n, w.data(), n + 1, source, true);
                check(tight == n + 1 && source == EXACT_STRIDE, "tight split budget");
            }
        }
    };
    for (int n : {252, 256, 260, 264, 268, 500, 504, 508, 512, 516, 520, 524, 1000, 1028, 2304,
                  4096, 8192}) {
        for (int d : {n / 2 - 1, n / 2 + 1})
            for (int shift : {0, 1, n - 1, n / 2 - 2, n / 2, n / 3}) {
                run(n, d, shift, 0, 0);
                run(n, d, shift, 7, 3);
            }
    }
    if (full) {
        for (int n = 260; n <= 4096; n += 4)
            run(n, n / 2 + (local() & 1 ? 1 : -1), int(local() % n), 0, 3);
        run(1000000, 500001, 0, 0, 0);
        run(1000000, 499999, 123456, 0, 3);
    }
}

void largeChecks() {
    // The full-size cutoff in verify() uses interval composition. Exercise
    // both dense and nearly empty words with many repeated boundaries.
    for (int n : {131071, 131072, 524287, 524288, 2000000}) {
        Vec x(n), w(1026, n);
        std::iota(x.begin(), x.end(), 0);
        for (int j = 0; j < 1024; j += 2) {
            w[j] = w[j + 1] = 2 + int(rng() % (n - 1));
        }
        check(q::verify(x.data(), n, w.data(), 1026), "cancellation");
        check(!q::verify(x.data(), n, w.data(), 1025), "missing last flip");
        if (n == 131072 || n == 524288) {
            std::shuffle(x.begin(), x.end(), rng);
            sample(x);
        }
    }
}

void packedTurns() {
    for (int n : {14, 31, 32, 33, 64, 100, 128, 255, 256, 257, 511, 2048, 2304}) {
        Vec x(n);
        std::iota(x.begin(), x.end(), 0);
        q::WordArray p(x.data(), n);
        for (int k = 2; k <= n; ++k) {
            p.flip(k);
            std::reverse(x.begin(), x.begin() + k);
            check(std::equal(x.begin(), x.end(), p.p) && p.p[n] == n, "word reversal");
        }
        if (n < 256) {
            q::ByteInverse<256> y(x.data(), n);
            for (int k = 2; k <= n; ++k) {
                y.flip(k);
                std::reverse(x.begin(), x.begin() + k);
                for (int j = 0; j < n; ++j)
                    check(y.label(j) == x[j] && y.pos(x[j]) == j, "byte rank");
                check(y.pos(n) == n && y.label(n) == n, "byte plate");
            }
        }
        randomTurns(n);
    }
}
} // namespace

int main(int argc, char **argv) {
    std::string mode = argc > 1 ? argv[1] : "smoke";
    inputTests();
    suffixChecks();
    lookahead();
    nearStrides(mode == "full");
    splitStrides(mode == "full");
    packedTurns();
    packedRunChecks();
    if (mode != "smoke")
        largeChecks();
    exhaustive(mode == "exhaustive" ? 12 : mode == "full" ? 10 : 8);
    for (int n : {10,  11,  12,   13,   14,   16,   20,   23,   24,   31,   32,   33,   63,
                  64,  65,  99,   127,  128,  129,  191,  192,  193,  254,  255,  256,  257,
                  511, 512, 1000, 1536, 1537, 2048, 2303, 2304, 2305, 4096, 4097, 8192, 65536}) {
        Vec x(n);
        int count = n > 8192 ? 1 : n > 2304 ? 4 : mode == "full" ? 60 : 10;
        for (int trial = 0; trial < count; ++trial) {
            std::iota(x.begin(), x.end(), 0);
            std::shuffle(x.begin(), x.end(), rng);
            sample(x);
            if (n <= q::denseLimit)
                compareViews(x);
            std::iota(x.begin(), x.end(), 0);
            for (int r = 0; r < 12; ++r)
                std::reverse(x.begin(), x.begin() + 2 + int(rng() % (n - 1)));
            sample(x);
            if (n <= q::denseLimit)
                compareViews(x);
            std::iota(x.begin(), x.end(), 0);
            std::rotate(x.begin(), x.begin() + 1 + int(rng() % (n - 1)), x.end());
            sample(x);
            std::reverse(x.begin(), x.end());
            sample(x);
            for (int d : {n / 2 - 1, n / 2 + 1})
                if (std::gcd(d, n) == 1) {
                    int shift = int(rng() % n);
                    for (int j = 0; j < n; ++j)
                        x[j] = int((1LL * j * d + shift) % n);
                    sample(x);
                    std::swap(x[rng() % n], x[rng() % n]);
                    sample(x);
                }
        }
    }
    std::puts("Quick solver tests passed.");
}
