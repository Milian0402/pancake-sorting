#include "traverse.hpp"
#include <iostream>
#include <set>
#include <sstream>
using namespace pancake::scale;

Word row(std::istream &in) {
    int len;
    ensure(bool(in >> len) && len >= 0 && len <= 256);
    Word r(len);
    for (int &x : r)
        ensure(bool(in >> x) && x >= 0);
    return r;
}

void replay(const View &parts, int n, const Word &moves, int limit) {
    Word start;
    ensure(int(moves.size()) <= limit);
    for (auto t : parts)
        for (int j = 0; j < t.len; ++j)
            start.push_back((t.first + t.dir * j + n) % n);
    ensure(int(start.size()) == n);
    for (int k : moves) {
        ensure(0 <= k && k <= n);
        if (k > 1)
            std::reverse(start.begin(), start.begin() + k);
    }
    for (int i = 0; i < n; ++i)
        ensure(start[i] == i);
}

template <class F> void instantiate(const Word &order, int count, F f) {
    int m = int(order.size());
    for (int variant : {0, 1}) {
        Word lengths(m);
        int n = 0, stop = 0;
        for (int i = 0; i < m; ++i) {
            int v = order[i], x = v / 3;
            ensure(!lengths.at(x));
            lengths[x] = v % 3 == 0 ? 1 : variant == 0 ? 2 : 4 + (x * 7 + 2) % 5;
            n += lengths[x];
            if (i < count)
                stop += lengths[x];
        }
        for (int cut = 0; cut < stop; cut++) {
            int first = (n - cut) % n;
            View parts(m);
            for (int v : order) {
                int x = v / 3;
                auto &t = parts[x];
                t = {first, lengths[x], lengths[x] == 1 ? 0 : 1};
                if (v % 3 == 2)
                    t.invert(n);
                first = (first + lengths[x]) % n;
            }
            f(parts, n, cut);
        }
    }
}

int main(int argc, char **argv) {
    if (argc != 3)
        return 2;
    Book book(argv[1]);
    std::ifstream angles(std::string(argv[1]) + "/angles.txt");
    std::string line;
    int total = 0, checked = 0, miss = 0;
    while (std::getline(angles, line)) {
        auto sep = line.find(',');
        ensure(sep != std::string::npos);
        Word order;
        int value = 0;
        for (char code : line.substr(0, sep)) {
            order.push_back(int(code) - 65);
            value += order.back() % 3 ? 10 : 8;
        }
        bool except = false;
        instantiate(order, 1, [&](const View &parts, int n, int) {
            Word moves;
            int k = (value + 2) / 5;
            if (Book::directEnd(parts, n, k, moves)) {
                replay(parts, n, moves, k);
                ++checked;
            } else {
                ensure(sep + 1 == line.size());
                except = true;
            }
        });
        ++total;
        miss += except;
    }
    ensure(total == 12032 && miss == 8);
    std::cout << "Signed orders " << total << ", exceptional " << miss << ", direct replays "
              << checked << std::endl;

    std::ifstream in(argv[2]);
    int limit, rows = 0, physical = 0;
    while (in >> limit) {
        Word key = row(in), cmd = row(in);
        int size;
        ensure(bool(in >> size) && size > 0 && size <= 256);
        std::vector<Word> ids(size);
        for (auto &g : ids)
            g = row(in);
        instantiate(Word(key.begin() + 1, key.end()), key.front(),
                    [&](const View &parts, int n, int) {
                        Book::Sheet sheet(size);
                        Word widths(size), prefix;
                        for (int i = 0; i < size; ++i)
                            for (int v : ids[i]) {
                                sheet[i].push_back(parts.at(v / 3));
                                widths[i] += sheet[i].back().len;
                            }
                        for (int op : cmd) {
                            int k = op / 2;
                            if (op % 2 == 0) {
                                ensure(k <= int(widths.size()));
                                int span = 0;
                                for (int j = 0; j < k; ++j)
                                    span += widths[j];
                                prefix.push_back(span);
                                std::reverse(widths.begin(), widths.begin() + k);
                            } else {
                                widths.at(k) += widths.at(k + 1);
                                widths.erase(widths.begin() + k + 1);
                            }
                        }
                        auto moves = book.windDown(std::move(sheet), cmd, n, prefix, limit);
                        replay(parts, n, moves, limit);
                        ++physical;
                    });
        ++rows;
    }
    ensure(in.eof() && rows == 39801);
    std::cout << "Checked all " << rows << " exceptional assignments on " << physical
              << " physical instances.\n";
}
