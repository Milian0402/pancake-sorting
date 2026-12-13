#include "traverse.hpp"
#include <iostream>

using namespace pancake::scale;

int main(int argc, char **argv) {
    if (argc != 2)
        return 2;
    Book book(argv[1]);
    long long cases = 0, interior = 0, miss = 0, paths = 0;
    for (const auto &[key, entries] : book.rescues) {
        const Word signs(key.begin() + 1, key.end());
        const int count = key.front(), m = int(signs.size());
        paths += entries.size();
        for (int variant : {0, 1, 2}) {
            Word lengths(m);
            int n = 0, prefix = 0;
            for (int j = 0; j < m; ++j) {
                int code = signs[j], i = code / 3;
                ensure(!lengths.at(i));
                lengths[i] = code % 3 == 0 ? 1
                                           : (variant == 0   ? 2
                                              : variant == 1 ? (i * 3 + 5) % 7 + 2
                                                             : (i * 13 + 1) % 19 + 2);
                n += lengths[i];
                if (j < count)
                    prefix += lengths[i];
            }
            // Every possible integer location of zero in the first
            // segment, plus one cut which should be left to the regular path.
            for (int cut = 0; cut <= prefix; cut++) {
                View parts(m);
                int y = (n - cut) % n;
                for (int x : signs) {
                    const int i = x / 3, len = lengths[i];
                    Piece t{y, len, len == 1 ? 0 : 1};
                    if (y + len > n + 1 && cut < prefix)
                        ++interior;
                    if (x % 3 == 2)
                        t.invert(n);
                    parts[i] = t;
                    y = (y + len) % n;
                }
                auto moves = book.rescueFromKey(parts, n, count, signs);
                if (cut == prefix) {
                    ensure(moves.empty());
                    ++miss;
                    continue;
                }
                Word p;
                for (auto v : parts)
                    for (int j = 0; j < v.len; ++j)
                        p.push_back((v.first + j * v.dir + n) % n);
                for (int k : moves) {
                    ensure(0 <= k && k <= n);
                    if (k > 1)
                        std::reverse(p.begin(), p.begin() + k);
                }
                for (int j = 0; j < n; ++j)
                    ensure(p[j] == j);
                ++cases;
            }
        }
    }
    std::cout << "Replayed " << book.rescues.size() << " exceptional patterns, " << paths
              << " routes, " << cases << " physical instances, " << interior
              << " strict interior breaks. Rejected " << miss << " out-of-segment cuts.\n";
}
