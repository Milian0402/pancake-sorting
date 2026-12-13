// Standalone verifier for the local improvement certificate.
// Reconstructs every possible answer to every query without using the
// generator, its candidate scores, or the compiled Lean checker.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <iterator>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
using Id = std::uint64_t;
using Row = std::vector<Id>;
using Edges = std::vector<std::pair<Id, Id>>;

void need(bool test, const char *why) {
    if (!test)
        throw std::runtime_error(why);
}
struct Cursor {
    const std::string &data;
    size_t pos;
    Id read(int n = 1) {
        Id val = 0, power = 1;
        for (int i = 0; i < n; ++i) {
            unsigned ch = static_cast<unsigned char>(data.at(pos++));
            need(33 <= ch && ch <= 126, "invalid digit");
            val += power * (ch - 33);
            power *= 94;
        }
        return val;
    }
};
struct Audit {
    std::string bytes;
    Row keys;
    size_t base = 0, root = 0;
    int depth = 0, worst = 0, high = 0, maxPool = 0;
    bool first;
    size_t visits = 0, peeks = 0, asks = 0, leaves = 0;
    std::set<Id> touched{1};
    std::map<size_t, size_t> records;
    std::map<int, int> gains;
    std::map<int, int> changed;
    Audit(const std::string &path, bool isOpening) : first(isOpening) {
        std::ifstream in(path, std::ios::binary);
        need(in.good(), "cannot read plan");
        bytes.assign(std::istreambuf_iterator<char>(in), {});
        Cursor c{bytes, 0};
        size_t count = c.read(3);
        root = c.read(5);
        depth = int(c.read());
        std::set<Id> present;
        for (size_t i = 0; i < count; ++i) {
            Id x = c.read(8);
            need(x == 1 || present.count(x / 4), "missing parent");
            need(present.insert(x).second, "duplicate name");
            keys.push_back(x);
        }
        base = c.pos;
        need(keys.at(0) == 1, "wrong origin");
    }

    void word(Cursor &c, const Row &row, const Edges &edges) {
        ++leaves;
        int n = int(c.read()), width = 1;
        if (n == 93) {
            n = int(c.read(2));
            width = 2;
        }
        Edges bars;
        int start = 0, turns = 0;
        for (auto x : row) {
            bars.emplace_back(x, x);
            start += x ? 8 : 0;
        }
        for (int j = 0; j < n; ++j) {
            int cmd = int(c.read(width));
            size_t k = cmd / 2;
            if (cmd % 2) {
                need(k + 1 < bars.size(), "join overrun");
                auto a = bars[k].second, b = bars[k + 1].first;
                need(a && b && a != b, "join inside unknown material");
                bool linked = false;
                for (auto [x, y] : edges)
                    linked |= (x == a && y == b) || (x == b && y == a);
                need(linked, "missing adjacency");
                bars[k].second = bars[k + 1].second;
                bars.erase(bars.begin() + k + 1);
            } else {
                ++turns;
                need(k <= bars.size(), "prefix overrun");
                for (size_t i = 0; i < k; ++i)
                    std::swap(bars[i].first, bars[i].second);
                std::reverse(bars.begin(), bars.begin() + k);
            }
        }
        int end = 0, singles = 0;
        for (auto [x, y] : bars)
            if (x) {
                end += (x == y) ? 8 : 10;
                singles += (x == y);
            }
        int credit = start - end - 5 * turns;
        need(credit >= (first ? 6 : 1) && turns <= (first ? 10 : 9), "insufficient saving");
        high = std::max(high, turns);
        ++gains[credit];
        ++changed[start / 8 - singles];
    }

    void visit(const Row &row, const Edges &edges, size_t pc, int level) {
        ++visits;
        worst = std::max(worst, level);
        need(level <= depth && level <= 100, "bad depth");
        maxPool = std::max(maxPool, int(row.size()));
        Cursor c{bytes, base + pc};
        int op = int(c.read());
        if (!op)
            word(c, row, edges);
        else {
            need(op == 1 || op == 2, "unknown opcode");
            Id name = keys.at(c.read(2));
            Id x = name / 4;
            int d = int(name % 4);
            need(std::find(row.begin(), row.end(), x) != row.end(), "parent not in view");
            need(std::find(row.begin(), row.end(), name) == row.end(), "name is not fresh");
            touched.insert(name);
            size_t gap = op == 2 ? c.read() : 0;
            size_t count = c.read(2);
            auto run = [&](const Row &a, const Edges &e) {
                need(count > 0, "missing child");
                --count;
                auto i = c.read(5);
                need(i < pc, "cycle");
                visit(a, e, i, level + 1);
            };
            if (op == 2) {
                ++peeks;
                need(row.at(gap) == 0, "missing gap");
                if (d == 2)
                    need(gap && row.at(gap - 1) == x, "no left boundary");
                else
                    need(d == 3 && row.at(gap + 1) == x, "no right boundary");
                Row empty = row;
                empty.erase(empty.begin() + gap);
                run(empty, edges);
                Row seen = row;
                seen.insert(seen.begin() + gap + (d == 3), name);
                run(seen, edges);
            } else {
                ++asks;
                need(d < 2, "wrong label direction");
                auto from = [&](auto t) { return d ? t.second : t.first; };
                auto to = [&](auto t) { return d ? t.first : t.second; };
                Id previous = 0;
                for (auto e : edges) {
                    need(from(e) != x, "repeated query");
                    if (to(e) == x)
                        previous = from(e);
                }
                auto link = [&](const Row &r, Id y) {
                    Edges next = edges;
                    if (d)
                        next.emplace_back(y, x);
                    else
                        next.emplace_back(x, y);
                    run(r, next);
                };
                for (Id y : row)
                    if (y && x != y && previous != y) {
                        bool possible = true;
                        for (auto e : edges)
                            possible &= (to(e) != y);
                        if (possible)
                            link(row, y);
                    }
                for (size_t i = 0; i < row.size(); ++i)
                    if (!row[i]) {
                        Row v = row;
                        v.insert(v.begin() + i, {0, name});
                        link(v, name);
                    }
            }
            need(!count, "extra child");
        }
        auto [it, ok] = records.emplace(base + pc, c.pos);
        need(ok || it->second == c.pos, "inconsistent width");
    }
    void run() {
        visit(first ? Row{1, 0} : Row{0, 1, 0}, {}, root, 1);
        size_t last = base;
        for (auto [addr, end] : records) {
            need(addr == last, "unreachable or overlapping record");
            last = end;
        }
        need(last == bytes.size() && touched.size() == keys.size(), "unused data");
        need(worst == depth && leaves + peeks + asks == visits, "bad counts");
        std::cout << keys.size() << " paths, " << records.size() << " records, " << visits
                  << " visits\n"
                  << asks << " label queries, " << peeks << " gap inspections, " << leaves
                  << " word checks\n"
                  << "depth " << worst << ", max tokens " << maxPool << ", max turns " << high
                  << "\nsaved fifths";
        for (auto [c, n] : gains)
            std::cout << " " << c << "=" << n;
        std::cout << "\nconsumed singletons";
        for (auto [c, n] : changed)
            std::cout << " " << c << "=" << n;
        std::cout << "\n";
    }
};
} // namespace

int main(int argc, char **argv) {
    try {
        bool first = argc == 3 && std::string(argv[2]) == "--opening";
        need(argc == 2 || first, "usage: local FILE [--opening]");
        Audit(argv[1], first).run();
    } catch (const std::exception &e) {
        std::cerr << e.what() << "\n";
        return 1;
    }
}
