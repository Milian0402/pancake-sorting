#include <cstdio>
#include <random>
#include <numeric>
#include "classics.hpp"
#include "quick_index.hpp"
#include "quick_layers.hpp"
#include "quick_packed.hpp"

using namespace historical;

static void same(Run a, Run b) {
    if (a.lo != b.lo || a.hi != b.hi || a.first != b.first || a.last != b.last)
        throw std::logic_error("cyclic index disagreement");
}

template <class T> void compareRuns(T &fast, const std::vector<int> &p, std::mt19937 &g) {
    int n = int(p.size());
    Flat<> flat(p.data(), n);
    // Force the representation change, including the case of one long
    // cyclic run and the last partial word at each layer of the index.
    fast.account(12 * n + 1);
    auto test = [&](int i) {
        auto expected = flat.at(i);
        same(expected, fast.at(i));
        same(expected, fast.find(flat.label(i)));
    };
    for (int j = 0; j < (n > 100000 ? 8 : n > 4096 ? 64 : 200); ++j) {
        int k = j % 9 == 0 ? n : 2 + int(g() % (n - 1));
        test(0);
        test(k - 1);
        test(g() % n);
        if (k == n || j % 3 == 0)
            fast.turn(k);
        else if (j % 3 == 1) {
            if (fast.cut(flat.label(k), k) != k)
                throw std::logic_error("prefix rank");
        } else if (fast.throughLabel(flat.label(k - 1), k) != k)
            throw std::logic_error("through rank");
        flat.turn(k);
        test(0);
        test(k - 1);
        test(k % n);
    }
}

static void indexCheck() {
    std::mt19937 g(172103);
    for (int n : {3,   4,    5,    7,    9,    63,   64,    65,     127,    128,    129,    257,
                  511, 1000, 2304, 4095, 4096, 4097, 65536, 262143, 262144, 262145, 2000000}) {
        std::vector<int> p(n);
        std::iota(p.begin(), p.end(), 0);
        std::rotate(p.begin(), p.begin() + n / 3, p.end());
        for (int pass = 0; pass < 2; ++pass) {
            if (n <= pancake::quick::denseLimit) {
                historical::Quick<pancake::quick::WordArray, false, true> a(p.data(), n);
                compareRuns(a, p, g);
            } else if (n < 131072) {
                historical::Quick<pancake::quick::Pieces, true> a(p.data(), n,
                                                                  int(3 * std::sqrt(n)));
                compareRuns(a, p, g);
            } else {
                historical::Quick<pancake::quick::Layers, true> a(p.data(), n);
                compareRuns(a, p, g);
            }
            std::shuffle(p.begin(), p.end(), g);
        }
    }
    std::puts("Cyclic index checked through 2000000 labels");
}

int main(int argc, char **argv) {
    int last = argc > 1 ? std::atoi(argv[1]) : 9;
    int trials = argc > 2 ? std::atoi(argv[2]) : 20000;
    if (last < 0 || last > 12 || trials < 0)
        return 2;
    indexCheck();
    std::mt19937 gen(23);
    Audit audits[2]{};
    for (int n : {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 24, 32, 64, 100, 256, 512}) {
        if (n > last && n <= 10)
            continue;
        if (!trials && n > last)
            break;
        std::vector<int> p(n), w(2 * n + 32);
        std::iota(p.begin(), p.end(), 0);
        int count = 0, miss = 0, high[2]{};
        do {
            if (n > last)
                std::shuffle(p.begin(), p.end(), gen);
            for (int c : {0, 1}) {
                Flat<> s(p.data(), n);
                int k = c ? solve<true, true>(s, w.data(), &audits[c])
                          : solve<false, true>(s, w.data(), &audits[c]);
                if (k < 0) {
                    ++miss;
                    continue;
                }
                if (k > 2 * n + 4 || (c ? 11 * k > 18 * n + 22 : 3 * k > 5 * n + 5))
                    return 3;
                high[c] = std::max(high[c], k);
                auto q = p;
                for (int i = 0; i < k; ++i) {
                    if (w[i] < 2 || w[i] > n)
                        std::abort();
                    std::reverse(q.begin(), q.begin() + w[i]);
                }
                if (!std::is_sorted(q.begin(), q.end())) {
                    fprintf(stderr, "bad n=%d c=%d\n", n, c);
                    return 2;
                }
            }
            ++count;
        } while (n <= last ? std::next_permutation(p.begin(), p.end()) : count < trials);
        printf("n=%d checks=%d miss=%d max=%d,%d\n", n, count, miss, high[0], high[1]);
        fflush(stdout);
        if (miss)
            return 1;
    }
    auto &a = audits[1];
    printf("pairs: ");
    for (int i = 0; i < 100; ++i)
        if (a.pairs[i])
            printf("%d=%lld ", i, (long long)a.pairs[i]);
    printf("\nroutes: ");
    for (auto k : a.via)
        printf("%lld ", (long long)k);
    printf(" leaves=%d\n", int(std::count_if(a.ids, a.ids + 2289, [](auto x) { return x != 0; })));
}
