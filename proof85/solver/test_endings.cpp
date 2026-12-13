#include "traverse.hpp"
#include <iostream>

using namespace pancake::scale;

int main(int argc, char **argv) {
    if (argc != 2)
        return 2;
    Book book(argv[1]);
    int routes = 0, tests = 0, interior = 0;
    for (const auto &[key, entries] : book.table) {
        const int m = int(key.size());
        routes += int(entries.size());
        for (int kind = 0; kind < 3; ++kind) {
            // Vary the length of every bar. Each cyclic offset places
            // zero at a different index, including every interior break.
            Word lengths(m);
            int n = 0, allowance = 0;
            for (int x : key) {
                int i = x / 3;
                ensure(!lengths.at(i));
                lengths[i] = x % 3 == 0 ? 1
                                        : (kind == 0   ? 2
                                           : kind == 1 ? (i * 3 + 5) % 7 + 2
                                                       : (i * 13 + 1) % 19 + 2);
                n += lengths[i];
                allowance += lengths[i] == 1 ? A : B;
            }
            for (int direction : {1, -1})
                for (int shift = 0; shift < n; ++shift) {
                    View parts(m);
                    int y = shift;
                    for (int x : key) {
                        const int i = x / 3, len = lengths[i];
                        Piece t{y, len, len == 1 ? 0 : direction};
                        if (x % 3 == 2)
                            t.invert(n);
                        parts[i] = t;
                        y = (y + direction * len + n) % n;
                    }
                    Word p;
                    for (auto t : parts) {
                        for (int j = 0; j < t.len; ++j) {
                            int z = (t.first + j * t.dir + n) % n;
                            if (z == 0 && j > 0 && j + 1 < t.len)
                                ++interior;
                            p.push_back(z);
                        }
                    }
                    auto cuts = book.endingFromKey(parts, n, direction, key);
                    ensure(int(cuts.size()) <= reserve(allowance));
                    for (int k : cuts) {
                        // The runtime drops zero- and one-element actions.
                        ensure(0 <= k && k <= n);
                        if (k >= 2)
                            std::reverse(p.begin(), p.begin() + k);
                    }
                    for (int j = 0; j < n; ++j)
                        ensure(p[j] == j);
                    ++tests;
                }
        }
    }
    std::cout << "Replayed " << book.table.size() << " patterns, " << routes << " routes, "
              << tests << " physical instances, " << interior << " strict interior breaks"
              << std::endl;
}
