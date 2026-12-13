#include "classics.hpp"
#include <random>

using namespace historical;
using V = std::vector<int>;
// Independent potential by rescanning the entire stack before and after the
// word. This does not call payment() or use the matcher's symbolic weights.
static int potential(Flat<> &s) {
    int value = 0;
    for (int i = 0; i < s.n;) {
        Run r = s.at(i);
        value += r.single() ? 18 : 24;
        i = r.hi;
    }
    return value;
}
int main(int argc, char **argv) {
    std::mt19937 g(573241);
    long long loops = argc > 1 ? std::atoll(argv[1]) : 1000000;
    if (loops <= 0 || loops > 100000000)
        return 2;
    for (int x : {3, 8, 9, 88}) {
        int preds = 0, expanded = 0;
        for (int iter = 0; iter < loops; iter++) {
            // Shuffled gaps. Choose a block at the top for 8 and 9 and
            // force the two target labels at the backs of the runs A,D.
            // In 8-8 force a block and in x-1 a singleton pair I and H.
            int n = 12 + g() % 32;
            int y = x == 88 ? 8 : x;
            V p;
            p.reserve(n);
            V a{n - 2, n - 1}, b{2}, i, h, k;
            V u;
            p.push_back(0);
            if (y == 3)
                b.push_back(1);
            else
                p.push_back(1);
            if (y == 9)
                std::swap(a, b);
            for (int j = 3; j <= n - 3; j++)
                u.push_back(j);
            int t = g() % (int(u.size()) - (x == 88 ? 3 : 1));
            if (x == 88) {
                V c{u[t], u[t + 1], u[t + 2], u[t + 3]};
                if (g() & 1)
                    std::reverse(c.begin(), c.end());
                i.push_back(c[1]);
                i.push_back(c[2]);
                h.push_back(c[0]);
                k.push_back(c[3]);
                u.erase(u.begin() + t, u.begin() + t + 4);
            } else {
                h.push_back(u[t]);
                i.push_back(u[t + 1]);
                if (g() & 1)
                    std::swap(h, i);
                u.erase(u.begin() + t, u.begin() + t + 2);
            }
            std::vector<V> parts{a, b, h};
            parts[0].insert(parts[0].end(), i.begin(), i.end());
            if (!k.empty())
                parts.push_back(k);
            for (int j = 0; j < int(u.size());) {
                unsigned roll = g();
                int r = 1 + int(roll % (g() & 1 ? 2 : 6));
                if (r + j > int(u.size()))
                    r = int(u.size()) - j;
                V v(u.begin() + j, u.begin() + j + r);
                if (g() & 1)
                    std::reverse(v.begin(), v.end());
                parts.push_back(v);
                j += r;
            }
            std::shuffle(parts.begin(), parts.end(), g);
            for (auto &v : parts)
                p.insert(p.end(), v.begin(), v.end());
            Flat<> s(p.data(), n);
            Root root = classify(s);
            if (root.which != y)
                continue;
            int w[20];
            int m = root.moves(w), delta = 0;
            for (int j = 0; j < m; j++) {
                delta += payment(s, w[j]);
                s.turn(w[j]);
            }
            if (delta >= 11 * m)
                continue;
            auto next = classify(s);
            if (next.which != (x == 88 ? 8 : 1))
                continue;
            ++preds;
            s.p = p;
            archive::Matcher<Flat<>> match{s, {root.top, root.a, root.b}, w};
            int group = 10 * y + next.which;
            if (match.lookup(group))
                continue;
            int found = match.lookup<true>(group);
            if (found) {
                ++expanded;
                int before = potential(s);
                for (int j = 0; j < found; j++) {
                    if (w[j] < 0 || w[j] > n)
                        std::abort();
                    s.turn(w[j]);
                }
                if (before - potential(s) < 11 * found)
                    throw std::logic_error("insufficient gain");
                continue;
            }
            std::fprintf(stderr, "unmatched group %d at draw %d\n", group, iter);
            return 1;
        }
        std::printf("group %d draws %lld cases %d refined %d missed 0\n", x == 88 ? 88 : 10 * x + 1,
                    loops, preds, expanded);
        fflush(stdout);
    }
}
