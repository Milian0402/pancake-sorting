#pragma once
#include <random>
#include <numeric>
#include <algorithm>
#include <vector>
#include <string>
namespace gen {
struct Generator {
    std::mt19937_64 g;
    explicit Generator(uint64_t seed) : g(seed) {}
    int rand(int m) {
        uint64_t k = uint64_t(m), v;
        do
            v = g();
        while (v < (-k % k));
        return int(v % k);
    }
    template <class T> void shuffle(std::vector<T> &p) {
        for (int i = int(p.size()); i > 1; --i)
            std::swap(p[rand(i)], p[i - 1]);
    }
    int stride(int n) {
        if (n < 5)
            return 1;
        for (int i = 0; i < 100; ++i) {
            int d = 2 + rand(n - 3);
            if (std::gcd(n, d) == 1)
                return d;
        }
        return n - 1;
    }
    std::vector<int> affine(int n, int d, int b = 0) {
        std::vector<int> p(n);
        for (int i = 0; i < n; ++i) {
            p[i] = b;
            b += d;
            if (b >= n)
                b -= n;
        }
        return p;
    }
    std::vector<int> make(std::string f, int n) {
        std::vector<int> p(n);
        std::iota(p.begin(), p.end(), 0);
        if (n <= 1)
            return p;
        if (f == "uniform")
            shuffle(p);
        else if (f == "reverse")
            std::reverse(p.begin(), p.end());
        else if (f == "rotated" || f == "reflected") {
            std::rotate(p.begin(), p.begin() + 1 + rand(n - 1), p.end());
            if (f == "reflected")
                std::reverse(p.begin(), p.end());
        } else if (f == "flips") {
            for (int j = 1 + rand(12); j > 0; --j)
                std::reverse(p.begin(), p.begin() + 2 + rand(n - 1));
        } else if (f == "swaps") {
            for (int j = 1 + rand(6); j > 0; --j) {
                int a = rand(n);
                int b = rand(n);
                std::swap(p[a], p[b]);
            }
        } else if (f == "prefix") {
            for (int i = std::min(n, 16); i > 1; --i)
                std::swap(p[i - 1], p[rand(i)]);
        } else if (f == "intervals" || f == "pairs" || f == "triples" || f == "chunks" ||
                   f == "mixed") {
            std::vector<std::pair<int, int>> pieces;
            if (f == "intervals") {
                std::vector<int> cuts{0, n};
                for (int j = 2 + rand(30); j > 0; --j)
                    cuts.push_back(1 + rand(n - 1));
                std::sort(cuts.begin(), cuts.end());
                for (int i = 1; i < int(cuts.size()); ++i)
                    if (cuts[i] != cuts[i - 1])
                        pieces.push_back({cuts[i - 1], cuts[i]});
            } else {
                for (int i = 0; i < n;) {
                    int width = f == "pairs"     ? 2
                                : f == "triples" ? 3
                                : f == "chunks"  ? 8
                                                 : 1 + rand(5);
                    pieces.push_back({i, std::min(i + width, n)});
                    i += width;
                }
            }
            shuffle(pieces);
            int k = 0;
            for (auto [a, b] : pieces) {
                if (rand(2))
                    for (int j = a; j < b; ++j)
                        p[k++] = j;
                else
                    for (int j = b - 1; j >= a; --j)
                        p[k++] = j;
            }
        } else if (f == "half")
            p = affine(n, n / 2 + (rand(2) ? 1 : -1));
        else if (f == "nearhalf" || f == "multiswap") {
            int d = n / 2 + (rand(2) ? 1 : -1);
            p = affine(n, d, rand(n));
            int errors = f == "nearhalf" ? 1 + rand(3) : 4 + rand(std::max(1, n / 50));
            for (int j = errors; j > 0; --j) {
                int a = rand(n);
                int b = rand(n);
                std::swap(p[a], p[b]);
            }
        } else if (f == "affine" || f == "offset" || f == "perturbed") {
            int d = stride(n);
            p = affine(n, d, f == "offset" ? rand(n) : 0);
            if (f == "perturbed")
                for (int j = 1 + rand(3); j > 0; --j) {
                    int a = rand(n);
                    int b = rand(n);
                    std::swap(p[a], p[b]);
                }
        } else if (f != "sorted")
            std::abort();
        return p;
    }
};
} // namespace gen
