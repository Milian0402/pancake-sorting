#include "rope.hpp"
#include <cassert>
#include <iostream>
#include <numeric>
#include <random>
using namespace pancake::scale;
int main() {
    std::mt19937 rng(624865);
    long long checked = 0;
    for (int n : {1, 2, 3, 7, 9, 13, 16, 30, 51, 255, 256, 500, 1000, 2048}) {
        std::vector<int> p(n);
        std::iota(p.begin(), p.end(), 0);
        for (int i = 0; i < 4; i++) {
            if (i)
                std::shuffle(p.begin(), p.end(), rng);
            Stack s(p.data(), n);
            for (int op = 0; op < 5000; op++) {
                auto t = s.state();
                assert(t.length == n && t.first == p[0] && t.last == p[n - 1]);
                int where = rng() % n, groups = 0, singles = 0;
                for (int l = 0, r = 1; l < n; l = r, ++r) {
                    while (r < n && s.near(p[r - 1], p[r]))
                        ++r;
                    groups++;
                    singles += int(r == l + 1);
                    if (!l)
                        assert(t.prefix == r);
                    if (r == n)
                        assert(t.suffix == n - l);
                    if (l <= where && where < r) {
                        auto [x, y] = (op % 2) ? s.locate(p[where]) : s.at(where);
                        assert(x == l && y.first == p[l] && y.last(n) == p[r - 1] &&
                               y.len == r - l);
                    }
                }
                assert(t.runs == groups && t.singles == singles);
                assert(s.sorted() == std::is_sorted(p.begin(), p.end()));
                int k = rng() % (n + 1);
                if (op % 100 == 0)
                    k = n;
                s.turn(k);
                std::reverse(p.begin(), p.begin() + k);
                ++checked;
            }
        }
        bool bad = false;
        p.back() = n;
        try {
            Stack trial(p.data(), n);
        } catch (const std::logic_error &) {
            bad = true;
        }
        assert(bad);
    }
    std::cout << "Verified " << checked << " rope updates\n";
}
