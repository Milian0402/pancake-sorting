#include "traverse.hpp"
#include <iostream>
#include <numeric>
#include <random>

using namespace pancake::scale;

unsigned firstDraw() {
    unsigned x = 229143;
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    return x;
}

// Make the first candidate land in a known run, or make its first label
// lookup enter the run. The next probe must see the unchanged stack.
Word challenge(int n, int offset) {
    int a = (int(firstDraw() % n) + offset + n) % n;
    Word p;
    int d = 5;
    while (std::gcd(n, d) != 1)
        ++d;
    for (int j = 0; j < n; ++j) {
        int v = (a + d * j) % n;
        if (v == (a + 1) % n)
            continue;
        p.push_back(v);
        if (!j)
            p.push_back((a + 1) % n);
    }
    ensure(int(p.size()) == n && Stack(p.data(), n).state().singles == n - 2);
    return p;
}

Counters replay(const Book &book, Word p, int samples) {
    Counters stats;
    int n = int(p.size());
    auto word = Runner(book, p.data(), n, stats).solve(samples);
    ensure(int(word.size()) <= cap(n));
    for (int k : word) {
        ensure(2 <= k && k <= n);
        std::reverse(p.begin(), p.begin() + k);
    }
    ensure(std::is_sorted(p.begin(), p.end()));
    return stats;
}

int main(int argc, char **argv) {
    if (argc != 2)
        return 2;
    Book book(argv[1]);
    int tested = 0, probes = 0, boosts = 0, openers = 0;
    for (int r : {1, 2, 5, 8, 11, 15, 18, 24}) {
        int n = 6 * (exposure + 1) * r + 2 * exposure + 4;
        ensure(rounds(n - 1) == r - 1 && rounds(n) == r);
        for (int k = n - 1; k <= n + 1; ++k) {
            int d = 3;
            while (std::gcd(k, d) != 1)
                ++d;
            Word p(k);
            for (int j = 0; j < k; ++j)
                p[j] = j * d % k;
            Counters c = replay(book, p, k == n ? -1 : 4);
            ensure(c.openers == 1 && c.boosts <= rounds(k) && c.probes >= c.boosts);
            probes += c.probes;
            boosts += c.boosts;
            openers += c.openers;
            ++tested;
        }
        if (r < 11)
            continue;
        for (int offset : {0, 1, -2}) {
            Counters c = replay(book, challenge(n, offset), r & 1 ? -1 : 0);
            ensure(c.openers == 0 && c.boosts > 0 && c.boosts <= r);
            if (offset == 0)
                ensure(c.probes > c.boosts);
            probes += c.probes;
            boosts += c.boosts;
            ++tested;
        }
    }
    ensure(openers == 24 && probes > boosts && boosts > 0);
    std::cout << "Replayed " << tested << " boundary stacks, " << openers << " openings, "
              << boosts << " local improvements, " << probes - boosts << " blocked probes.\n";
}
