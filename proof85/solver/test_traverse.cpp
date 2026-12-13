#include "traverse.hpp"
#include <cassert>
#include <chrono>
#include <iostream>
#include <numeric>
#include <random>
#include <sstream>
using namespace pancake::scale;
int main(int argc, char **argv) {
    if (argc != 2)
        return 2;
    Book book(argv[1]);
    std::mt19937 gen(231884);
    Counters c;
    int total = 0;
    auto test = [&](Word p) {
        int n = p.size();
        try {
            auto out = Runner(book, p.data(), n, c).solve();
            ensure(int(out.size()) <= cap(n));
            for (int k : out) {
                ensure(k >= 2 && k <= n);
                std::reverse(p.begin(), p.begin() + k);
            }
            ensure(std::is_sorted(p.begin(), p.end()));
            total++;
            return int(out.size());
        } catch (const std::exception &e) {
            std::cerr << "Failure " << total << " " << e.what() << "\n";
            for (int x : p)
                std::cerr << x << " ";
            std::cerr << std::endl;
            throw;
        }
    };
    for (int n = 0; n <= 10; n++) {
        Word p(n);
        std::iota(p.begin(), p.end(), 0);
        do {
            test(p);
        } while (std::next_permutation(p.begin(), p.end()));
    }
    std::ifstream in(std::string(argv[1]) + "/challenge.txt");
    std::string line;
    int challenge = 0;
    while (std::getline(in, line)) {
        std::istringstream iss(line);
        int x;
        Word p;
        while (iss >> x)
            p.push_back(x);
        test(p);
        ++challenge;
    }
    ensure(challenge == 44);
    std::cout << "Checked " << total << " stacks before random tests" << std::endl;
    for (int n = 10; n <= 350; n++) {
        Word p(n);
        std::iota(p.begin(), p.end(), 0);
        for (int i = 0; i < (n <= 40 ? 2000 : 100); ++i) {
            std::shuffle(p.begin(), p.end(), gen);
            test(p);
            if (i % 4 == 0) {
                std::iota(p.begin(), p.end(), 0);
                for (int j = gen() % (n / 2) + 1; j > 0; --j)
                    std::reverse(p.begin(), p.begin() + 2 + gen() % (n - 1));
                test(p);
            }
        }
        for (int d = 1; d < n; ++d)
            if (std::gcd(n, d) == 1) {
                int b = gen() % n;
                for (int j = 0; j < n; j++)
                    p[j] = (b + d * j) % n;
                test(p);
            }
        if (n % 50 == 0 || n == 10)
            std::cout << n << " " << total << " closing " << c.closings << " exact " << c.exact
                      << std::endl;
    }
    for (int n : {200, 1000, 10000, 50000, 100000, 200000}) {
        Word p(n);
        std::iota(p.begin(), p.end(), 0);
        std::shuffle(p.begin(), p.end(), gen);
        auto before = std::chrono::steady_clock::now();
        auto word = Runner(book, p.data(), n, c).solve();
        double ms =
            std::chrono::duration<double>(std::chrono::steady_clock::now() - before).count() *
            1000.;
        for (int k : word) {
            ensure(k >= 2 && k <= n);
            std::reverse(p.begin(), p.begin() + k);
        }
        ensure(std::is_sorted(p.begin(), p.end()));
        std::cout << n << " flips " << word.size() << " cap " << cap(n) << " ms " << ms
                  << std::endl;
    }
    std::cout << "Passed " << total << " + 6, " << c.episodes << " episodes, " << c.lookups
              << " instructions" << std::endl;
}
