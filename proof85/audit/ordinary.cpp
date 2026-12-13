// File-format and arithmetic cross-check, independent of the optimizer and Lean.
// c++ -std=c++17 -O3 ordinary.cpp -o ordinary
// ./ordinary DIRECTORY [--prices|--fixtures]
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <iterator>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;

using Word = vector<int>;
using Piece = pair<int, int>;
using View = vector<Piece>;
using Routes = map<Word, vector<Word>>;
constexpr Piece gap{-1, -1};
void need(bool good, const string &what) {
    if (!good)
        throw runtime_error(what);
}
string load(const string &fn) {
    ifstream in(fn, ios::binary);
    need(in.good(), "cannot read " + fn);
    return string(istreambuf_iterator<char>(in), istreambuf_iterator<char>());
}
struct Cursor {
    const string &bytes;
    size_t i;
    int digit() {
        int k = bytes.at(i++) - 33;
        need(k >= 0 && k < 94, "bad digit");
        return k;
    }
    int number(int n) {
        int64_t k = 0, base = 1;
        while (n--) {
            k += base * digit();
            base *= 94;
        }
        need(k <= INT32_MAX, "integer too large");
        return int(k);
    }
    Word word() {
        int len = digit(), width = 1;
        if (len == 93) {
            len = number(2);
            width = 2;
        }
        Word w(len);
        for (int &v : w)
            v = number(width);
        return w;
    }
};
struct Price {
    static constexpr int a = 8, b = 10, c = 5;
    int weight(const View &p) const {
        int w = 0;
        for (auto t : p)
            if (t != gap)
                w += t.first == t.second ? a : b;
        return w;
    }
    int allowance(int w) const {
        return max(w >= 46   ? 50
                   : w >= 40 ? 45
                   : w >= 36 ? 40
                   : w >= 28 ? 35
                   : w >= 20 ? 25
                             : 20,
                   w + 2);
    }
};
Piece edge(int x, int y) { return minmax(x, y); }
bool linked(const View &e, int x, int y) {
    return find(e.begin(), e.end(), edge(x, y)) != e.end();
}
void reverseSigns(Word &x, int k) {
    need(k >= 0 && size_t(k) <= x.size(), "bad symbolic length");
    reverse(x.begin(), x.begin() + k);
    for (int i = 0; i < k; ++i)
        if (x[i] % 3)
            x[i] += x[i] % 3 == 1 ? 1 : -1;
}

static vector<Word> parse(const string &row) {
    vector<Word> terms(1);
    for (size_t j = 0; j < row.size(); ++j) {
        unsigned v = static_cast<unsigned char>(row[j]);
        if (v == ',') {
            terms.emplace_back();
            continue;
        }
        if (v > 127) {
            need(v >= 194 && v <= 223, "bad route scalar");
            unsigned lo = static_cast<unsigned char>(row.at(++j));
            need((lo & 192) == 128, "bad continuation byte");
            v = (v - 192) * 64 + lo - 128;
        }
        need(v >= 65, "bad route scalar");
        terms.back().push_back(int(v) - 65);
    }
    return terms;
}
struct Endings {
    Routes table;
    set<Word> used;
    int count = 0;
    uint64_t expanded = 0, interior = 0;
    bool special;
    Price cost;
    Endings(const string &filename, Price price, bool rewrites = false, bool angle = false)
        : special(rewrites), cost(price) {
        istringstream f(load(filename));
        string row;
        while (getline(f, row)) {
            auto terms = parse(row);
            Word key = terms.front();
            terms.erase(terms.begin());
            if (angle) {
                need(terms.size() == 1 && !key.empty(), "bad order");
                bool identity = true;
                for (int i = 0; i < int(key.size()); ++i)
                    if (key[0] != 0 || key[i] / 3 != i || key[i] % 3 == 2)
                        identity = false;
                if (terms[0].empty() && !identity)
                    continue;
                key.insert(key.begin(), 1);
            }
            need(table.emplace(key, terms).second, "duplicate route key");
            check(key, terms);
        }
    }
    // A dot is reversible for free. A bar split by the target break is
    // replaced by two labeled bars, with reversed order if it points backwards.
    // Instantiate each non-singleton at a range of lengths. An empty
    // left half of a split is allowed. Independently reverse physical
    // prefixes and verify the resulting sequence of individual elements.
    void replay(const Word &original, const Word &key, int j, const Word &cmd) {
        for (int variant : {0, 1}) {
            Word lengths, start;
            int n = 0;
            for (int y : original) {
                start.push_back(n);
                int length = y % 3 == 0 ? 1 : variant ? 3 + ((y / 3 * 7 + 3) % 9) : 2;
                lengths.push_back(length);
                n += length;
            }
            Word desired;
            for (int y : key) {
                int f = start.at(y / 3);
                int len = lengths.at(y / 3);
                for (int t = 0; t < len; t++)
                    desired.push_back(f + (y % 3 == 2 ? len - 1 - t : t));
            }
            const int sym = key.at(j), piece = sym / 3;
            int base = 0;
            for (int z = 0; z < j; z++)
                base += lengths.at(key[z] / 3);
            int piv = lengths.at(piece);
            for (int cut = 0; cut < piv; cut++) {
                Word order(n), sizes = lengths;
                iota(order.begin(), order.end(), 0);
                if (sym % 3) {
                    int left = sym % 3 == 2 ? piv - cut : cut;
                    sizes.at(piece) = left;
                    sizes.insert(sizes.begin() + piece + 1, piv - left);
                }
                for (int k : cmd) {
                    need(k >= 0 && size_t(k) <= sizes.size(), "oversized piece prefix");
                    int len = accumulate(sizes.begin(), sizes.begin() + k, 0);
                    if (len > 1)
                        reverse(order.begin(), order.begin() + len);
                    reverse(sizes.begin(), sizes.begin() + k);
                }
                for (int i = 0; i < n; ++i)
                    if (order[i] != desired[(i + base + cut) % n])
                        throw runtime_error("physical replay mismatch");
                expanded++;
                interior += cut > 0;
            }
        }
    }
    void check(Word key, const vector<Word> &words) {
        int splits = 0;
        if (special) {
            splits = key.at(0);
            key.erase(key.begin());
        }
        const int n = int(key.size());
        need(n > 0, "empty route key");
        if (special)
            need(splits > 0 && splits <= n && int(words.size()) == splits, "bad rescue count");
        else
            need(int(words.size()) == 2 * n, "wrong route count");
        Word original(n, -1);
        for (int y : key) {
            need(original.at(y / 3) == -1, "duplicate symbol");
            original[y / 3] = y / 3 * 3 + (y % 3 != 0);
        }
        for (int d = 0; d < (special ? 1 : 2); ++d) {
            if (d)
                reverseSigns(key, n);
            for (int j = 0; j < (special ? splits : n); ++j) {
                Word source = original;
                int sym = key[j], head = sym, tail = -1;
                if (sym % 3) {
                    const int extra = 3 * n + 1;
                    source.insert(source.begin() + sym / 3 + 1, extra);
                    if (sym % 3 == 1) {
                        head = extra;
                        tail = sym;
                    } else {
                        head = sym;
                        tail = extra + 1;
                    }
                }
                Word target{head};
                target.insert(target.end(), key.begin() + j + 1, key.end());
                target.insert(target.end(), key.begin(), key.begin() + j);
                if (tail >= 0)
                    target.push_back(tail);
                auto &cmd = words[d * n + j];

                for (int k : cmd)
                    reverseSigns(source, k);
                need(source == target, "bad signed rotation");
                replay(original, key, j, cmd);
                ++count;
            }
        }
    }
    void requireKey(const Word &key, int limit) {
        auto it = table.find(key);
        need(it != table.end(), special ? "missing rescue" : "missing endgame");
        for (const auto &rotations : it->second)
            need(int(rotations.size()) <= limit, "plan exceeds allowance");
        used.insert(key);
    }
    void use(const View &view, const View &links, const Word &cmd, int limit) {
        Word size, order;
        View original;
        for (auto t : view) {
            size.push_back(t != gap);
            if (t != gap) {
                order.push_back(int(original.size()) * 3 + (t.first != t.second));
                original.push_back(t);
            }
        }
        for (int op : cmd) {
            int k = op / 2;
            if (op % 2) {
                size.at(k) += size.at(k + 1);
                size.erase(size.begin() + k + 1);
            } else {
                need(k <= int(size.size()), "long flip");
                reverseSigns(order, accumulate(size.begin(), size.begin() + k, 0));
                reverse(size.begin(), size.begin() + k);
            }
        }
        int last = -1;
        for (int sym : order) {
            auto [a, b] = original.at(sym / 3);
            if (sym % 3 == 2)
                swap(a, b);
            need(last < 0 || linked(links, last, a), "missing edge in terminal route");
            last = b;
        }
        need(last >= 0 && table.count(order), "uncovered endgame");
        requireKey(order, limit);
    }
};
int applyWord(View &p, const View &links, const Word &cmd) {
    int turns = 0;
    for (int op : cmd) {
        size_t k = op / 2;
        if (op % 2) {
            need(k + 1 < p.size() && p[k] != gap && p[k + 1] != gap, "invalid join position");
            need(linked(links, p[k].second, p[k + 1].first), "join without bond");
            p[k].second = p[k + 1].second;
            p.erase(p.begin() + k + 1);
        } else {
            need(k <= p.size(), "oversized cut");
            reverse(p.begin(), p.begin() + k);
            for (size_t i = 0; i < k; ++i)
                swap(p[i].first, p[i].second);
            ++turns;
        }
    }
    return turns;
}
int singles(const View &p) {
    return int(
        count_if(p.begin(), p.end(), [](Piece x) { return x != gap && x.first == x.second; }));
}
Word ports(const View &p) {
    Word out;
    for (auto [x, y] : p)
        if (x >= 0) {
            out.push_back(x);
            if (y != x)
                out.push_back(y);
        }
    return out;
}
int normalize(View &p, View &e) {
    unordered_map<int, int> id;
    for (auto &[x, y] : p)
        if (x >= 0) {
            bool single = (x == y);
            need(id.emplace(x, int(id.size())).second, "repeated label");
            if (!single)
                need(id.emplace(y, int(id.size())).second, "repeated endpoint");
            x = id.at(x);
            y = id.at(y);
        }
    View fresh;
    for (auto [x, y] : e)
        if (id.count(x) && id.count(y))
            fresh.push_back(edge(id.at(x), id.at(y)));
    e.swap(fresh);
    sort(e.begin(), e.end());
    return int(id.size());
}
string memoKey(int pc, int z, const View &p, const View &e) {
    string key = to_string(pc) + "|" + to_string(z) + "|";
    for (auto state : {&p, &e}) {
        for (auto [x, y] : *state) {
            need(x >= -1 && x < 253 && y >= -1 && y < 253, "port outside memo encoding");
            key.push_back(char(x + 1));
            key.push_back(char(y + 1));
        }
        key.push_back(char(255));
    }
    return key;
}

struct Rule {
    int u, w, k;
    Word form, cmd;
};
using Index = map<Word, pair<int, int>>;
static Word signature(const View &v) {
    Word out;
    for (auto t : v)
        out.push_back(t == gap ? 0 : t.first == t.second ? 1 : 2);
    return out;
}

struct Catalog {
    Index index;
    vector<Rule> rules;
    map<Word, vector<Word>> hard;
    set<Word> seen, acted;
    set<int> checked;
    Endings &repair, &angles;
    ofstream samples;
    static constexpr int weights[8] = {20, 28, 30, 32, 36, 40, 42, 46};
    // Count each permutation and sign assignment independently. A failed
    // collapsed order has to be handled in the previous alphabet.
    void shape(Word form, int w) {
        int n = int(form.size());
        Word s(n);
        iota(s.begin(), s.end(), 0);
        auto &fallback = hard[form];
        do {
            int fixed = 0;
            for (int j = 0; j < n; ++j)
                if (form[j] == 1)
                    fixed |= 1 << j;
            for (int mask = 0; mask < (1 << n); ++mask) {
                if (mask & fixed)
                    continue;
                Word key{1};
                for (int v : s)
                    key.push_back(3 * v + (form[v] == 1 ? 0 : 1 + ((mask >> v) & 1)));
                if (angles.table.count(key))
                    angles.requireKey(key, (w + 2) / 5);
                else
                    fallback.emplace_back(key.begin() + 1, key.end());
            }
        } while (next_permutation(s.begin(), s.end()));
    }
    Catalog(const string &dir, Endings &rep, Endings &ang, bool emit) : repair(rep), angles(ang) {
        if (emit) {
            samples.open("layouts.txt");
            need(bool(samples), "cannot write test layouts");
        }
        for (int m = 2; m <= 5; ++m)
            for (int mask = 0; mask < (1 << m); ++mask) {
                Word f;
                int w = 0;
                for (int j = 0; j < m; ++j) {
                    int k = (mask >> j) & 1;
                    f.push_back(k + 1);
                    w += 8 + 2 * k;
                }
                if (find(begin(weights), end(weights), w) != end(weights))
                    shape(f, w);
            }
        size_t exceptions = 0;
        for (auto &[x, y] : hard)
            exceptions += y.size();
        need(hard.size() == 29 && exceptions == 8, "incomplete order classification");
        cout << "shapes=" << hard.size() << " exceptions=" << exceptions
             << " ordinary_orders=" << angles.used.size() << '\n';
        istringstream f(load(dir + "compact.txt")), g(load(dir + "choice.txt"));
        string row;
        while (getline(f, row)) {
            auto fields = parse(row);
            need(fields.size() == 3 && fields[0].size() == 3, "invalid compact rule");
            rules.push_back({fields[0][0], fields[0][1], fields[0][2], fields[1], fields[2]});
        }
        while (getline(g, row)) {
            auto fields = parse(row);
            need(fields.size() == 2 && fields[1].size() == 3, "invalid rule hint");
            need(
                index.emplace(fields[0], make_pair(fields[1][0], 94 * fields[1][1] + fields[1][2]))
                    .second,
                "repeated incoming key");
        }
    }
    void close() {
        cout << "rules=" << checked.size() << " hints=" << seen.size()
             << " exception_orders=" << acted.size() << '\n';
        need(checked.size() == rules.size() && seen.size() == index.size(),
             "unvisited rule or hint");
        need(acted.size() == 8, "unexercised exceptional order");
        if (samples.is_open()) {
            samples.close();
            need(!samples.fail(), "test layout write error");
        }
    }
    void fixture(const Word &key, const Word &cmd, int limit, const vector<Word> &assignment) {
        if (!samples.is_open())
            return;
        auto put = [&](const Word &row) {
            samples << row.size();
            for (int x : row)
                samples << ' ' << x;
            samples << ' ';
        };
        samples << limit << ' ';
        put(key);
        put(cmd);
        samples << assignment.size() << ' ';
        for (auto &row : assignment)
            put(row);
        samples << '\n';
    }
};

struct Totals {
    uint64_t expanded = 1;
    int depth = 1;
};
struct Check {
    const string bytes;
    Price cost;
    Endings &ends;
    Catalog &book;
    uint64_t guards = 0, tests = 0, recovered = 0;
    bool share = true;
    unordered_map<string, Totals> memo;
    map<array<int, 3>, uint64_t> patterns;
    uint64_t payments = 0, hits = 0, closures = 0, terminal = 0, pruned = 0, projections = 0,
             lookups = 0;
    int maxTurns = 0;
    Check(string file, Price price, Endings &table, Catalog &save)
        : bytes(load(file)), cost(price), ends(table), book(save) {}
    // Replay the letter word with its hidden pieces made explicit. The
    // sizes of original pieces travel with the prefix. All possible
    // placements of up to 36 points of unseen material are covered.
    void testExpansion(const View &source, const Word &cmd, int limit,
                       const vector<Word> &assignment) {
        ++tests;
        vector<Word> chunks = assignment;
        vector<bool> blank;
        for (auto t : source)
            blank.push_back(t == gap);
        for (int op : cmd) {
            int k = op / 2;
            if (op % 2 == 0) {
                need(size_t(k) <= chunks.size(), "bad rescue length");
                reverse(chunks.begin(), chunks.begin() + k);
                reverse(blank.begin(), blank.begin() + k);
                for (int i = 0; i < k; i++)
                    reverseSigns(chunks[i], int(chunks[i].size()));
            } else {
                need(k + 1 < int(chunks.size()) && !blank[k] && !blank[k + 1], "unrealized join");
                chunks[k].insert(chunks[k].end(), chunks[k + 1].begin(), chunks[k + 1].end());
                chunks.erase(chunks.begin() + k + 1);
                blank.erase(blank.begin() + k + 1);
            }
        }
        vector<Word> groups;
        for (size_t j = 0; j < blank.size(); ++j) {
            if (blank[j])
                for (int sym : chunks[j])
                    groups.push_back({sym});
            else
                groups.push_back(chunks[j]);
        }
        Word shape;
        for (const auto &g : groups)
            shape.push_back(g.size() == 1 && g[0] % 3 == 0 ? 1 : 2);
        need(book.hard.count(shape), "uncovered endgame layout");
        for (const Word &order : book.hard.at(shape)) {
            book.acted.insert(order);
            Word key{int(groups.at(order[0] / 3).size())};
            for (int sym : order) {
                Word run = groups.at(sym / 3);
                if (sym % 3 == 2)
                    reverseSigns(run, int(run.size()));
                key.insert(key.end(), run.begin(), run.end());
            }
            book.repair.requireKey(key, limit);
            book.fixture(key, cmd, limit, assignment);
            ++recovered;
        }
    }
    void expand(const View &source, const Word &cmd, int limit, int rem, int id,
                vector<Word> &assignment) {
        if (rem < 0)
            return;
        size_t i = assignment.size();
        if (i == source.size()) {
            if (!rem)
                testExpansion(source, cmd, limit, assignment);
            return;
        }
        auto put = [&](Word group, int fee) {
            if (fee > rem)
                return;
            int length = int(group.size());
            assignment.push_back(std::move(group));
            expand(source, cmd, limit, rem - fee, id + 3 * length, assignment);
            assignment.pop_back();
        };
        if (source[i] == gap) {
            for (int m = 0; m * 8 <= rem; ++m)
                for (int mask = 0; mask < (1 << m); ++mask) {
                    Word group;
                    int fee = 0;
                    for (int j = 0; j < m; ++j) {
                        int bar = (mask >> j) & 1;
                        group.push_back(id + 3 * j + bar);
                        fee += 8 + 2 * bar;
                    }
                    put(group, fee);
                }
        } else
            put({id + (source[i].first != source[i].second)}, 0);
    }
    void pay(View p, const View &e, const Word &cmd, bool close = false) {
        View source = p;
        int before = cost.weight(p);
        int k = applyWord(p, e, cmd);
        int after = cost.weight(p);
        int reserve = cost.allowance(before);
        maxTurns = max(maxTurns, k);
        {
            if (close && p.size() == 1 &&
                (cost.c * (k + 4) <= reserve || (p.front().first == p.front().second && k == 0)))
                return;
            need(before > after && before >= after + cost.c * k && after >= cost.b,
                 "unfunded ordinary step");
            if (cost.c * (k + 4) > reserve) {
                ++terminal;
                ends.use(source, e, cmd, reserve / 5);
            }
        }
        // Since a run costs 8 or 10, enumerate the representable hidden
        // weights rather than relying on any precomputed guard locations.
        bool feasible[47] = {true};
        for (int i = 1; i <= 46; ++i)
            feasible[i] = (i >= 8 && feasible[i - 8]) || (i >= 10 && feasible[i - 10]);
        bool holes = find(source.begin(), source.end(), gap) != source.end();
        for (int u = after; u <= 46; ++u) {
            int w = u - after;
            if (!feasible[w] || (!holes && w > 0))
                continue;
            int amount = cost.allowance(before + w);
            if (5 * (k + 4) > amount) {
                need(!w, "cannot pay for rotation with unobserved pieces");
                continue;
            }
            if (amount >= cost.allowance(u) + 5 * k)
                continue;
            need(5 * k + u + 2 <= amount, "insufficient scaled credit");
            ++guards;
            Word key{u, w, int(source.size())};
            auto flags = signature(source);
            key.insert(key.end(), flags.begin(), flags.end());
            key.insert(key.end(), cmd.begin(), cmd.end());
            auto hit = book.index.find(key);
            need(hit != book.index.end(), "missing rule selector");
            book.seen.insert(key);
            auto [len, id] = hit->second;
            need(size_t(len) <= cmd.size(), "rule prefix overruns episode");
            auto &plan = book.rules.at(id);
            View mid = source, z;
            int prefix = applyWord(mid, e, Word(cmd.begin(), cmd.begin() + len));
            for (auto t : mid)
                if (t != gap || (w && (z.empty() || z.back() != gap)))
                    z.push_back(t);
            need(u == plan.u && plan.w == w && plan.form == signature(z), "bad dispatch to rule");
            View post = z;
            int suffix = applyWord(post, e, plan.cmd);
            need(suffix == plan.k && prefix + suffix <= k, "excessive rule cost");
            need(cost.weight(post) + w == u, "incorrect final weight");
            if (book.checked.insert(id).second) {
                vector<Word> assignment;
                expand(z, plan.cmd, suffix + (u + 2) / 5, w, 0, assignment);
            }
        }
        int ds = singles(source) - singles(p);
        ++patterns[{ds, int(source.size() - p.size()) - ds, k}];
        if (!close)
            ++payments;
    }
    Totals visit(int pc, View p, View e, int z, int level = 1) {
        ++lookups;
        need(level <= 1024, "depth cap");
        Cursor c{bytes, size_t(pc)};
        int op = c.digit();
        if (op == 0) {
            pay(p, e, c.word());
            return {};
        }
        z = normalize(p, e);
        if (op == 1) {
            need(p.empty(), "invalid stop");
            ++pruned;
            return {};
        }
        // Verify all children even if two branches point to the same address.
        // Memoization uses the address *and* the complete exposed state.
        string key;
        if (share) {
            key = memoKey(pc, z, p, e);
            auto hit = memo.find(key);
            if (hit != memo.end()) {
                ++hits;
                return hit->second;
            }
        }
        int n = int(p.size());
        Word active = ports(p);
        auto live = [&](int x) { return find(active.begin(), active.end(), x) != active.end(); };
        for (int x : active)
            need(0 <= x && x < z, "old label outside domain");
        for (auto [x, y] : e)
            need(0 <= x && x < z && 0 <= y && y < z, "edge outside domain");
        struct Child {
            View p, e;
            int z;
        };
        vector<Child> kids;
        if (op == 2) {
            int i = c.number(2), bot = c.digit();
            need(p.at(i) == gap && bot < 2, "peek outside gap");
            View empty = p;
            empty.erase(empty.begin() + i);
            kids.push_back({std::move(empty), e, z + 2});
            for (int y : {z, z + 1}) {
                View q = p;
                q.insert(q.begin() + i + bot, Piece{z, y});
                kids.push_back({std::move(q), e, z + 2});
            }
        } else if (op == 3) {
            Word cmd = c.word(), last = c.word();
            int x;
            auto addLink = [&](int y) {
                View a = e;
                a.push_back(edge(x, y));
                kids.push_back({p, std::move(a), z});
            };
            {
                View q = p;
                applyWord(q, e, cmd);
                need(!q.empty() && q[0] != gap, "observation has no head");
                x = q[0].first;
                need(live(x), "head not in original view");
                for (size_t i = 1; i < q.size(); ++i)
                    if (q[i] != gap) {
                        addLink(q[i].first);
                        if (q[i].first != q[i].second)
                            addLink(q[i].second);
                    }
                if (kids.empty()) {
                    ++closures;
                    View a = e, strip = p;
                    a.push_back(edge(x, q[0].second));
                    strip.erase(remove(strip.begin(), strip.end(), gap), strip.end());
                    pay(strip, a, last, true);
                }
            }
            for (int i = 0; i < n; ++i)
                if (p[i] == gap) {
                    for (int type = 0; type < 3; ++type) {
                        View q = p, a = e;
                        q.insert(q.begin() + i, {gap, Piece{z, z + (type != 0)}});
                        a.push_back(edge(x, z + (type == 2)));
                        kids.push_back({std::move(q), std::move(a), z + 2});
                    }
                }
        } else if (op == 4) {
            Word w = c.word();
            {
                ++projections;
                View q;
                size_t i = 0;
                for (int t : w) {
                    if (!t)
                        q.push_back(p.at(i++));
                    else {
                        q.push_back(gap);
                        i += t - 1;
                    }
                }
                need(i == p.size(), "non-exact projection");
                kids.push_back({std::move(q), e, z});
            }
        } else
            throw runtime_error("unknown or pending opcode");
        need(size_t(c.number(2)) == kids.size(), "wrong branch count");
        Totals total;
        for (auto &child : kids) {
            int addr = c.number(5);
            need(addr < pc, "cycle or forward reference");
            Totals sub = visit(addr, std::move(child.p), std::move(child.e), child.z, level + 1);
            need(sub.expanded <= UINT64_MAX - total.expanded, "count overflow");
            total.expanded += sub.expanded;
            total.depth = max(total.depth, 1 + sub.depth);
        }
        if (share)
            memo.emplace(std::move(key), total);
        return total;
    }
    Totals run(int pc, bool prices) {
        Totals t = visit(pc, {gap}, {}, 0);
        cout << "ordinary" << " pc=" << pc << " bytes=" << bytes.size()
             << " expanded=" << t.expanded << " depth=" << t.depth << " visits=" << lookups
             << " memo=" << memo.size() << " hits=" << hits << " payments=" << payments
             << " closures=" << closures << " terminal=" << terminal
             << " projections=" << projections << " guards=" << guards << " assignments=" << tests
             << " rescues=" << recovered << " stops=" << pruned << " max_turns=" << maxTurns
             << '\n';
        if (prices)
            for (auto [row, count] : patterns)
                cout << row[0] << ' ' << row[1] << ' ' << row[2] << ' ' << count << '\n';
        return t;
    }
};
int main(int argc, char **argv) {
    try {
        const string mode = argc == 3 ? argv[2] : "";
        need(argc == 2 || (argc == 3 &&
                           (mode == "--prices" || mode == "--fixtures" || mode == "--expanded")),
             "usage: ordinary DIR [--prices|--fixtures|--expanded]");
        string dir = string(argv[1]) + "/";
        Price cost;
        Endings routes(dir + "routes.txt", cost), repairs(dir + "rescue.txt", cost, true);
        Endings orders(dir + "angles.txt", cost, true, true);
        Catalog registry(dir, repairs, orders, mode == "--fixtures");
        Check body(dir + "tree.txt", cost, routes, registry);
        body.share = mode != "--expanded";
        const Totals total = body.run(8029869, mode == "--prices");
        registry.close();
        for (const auto *t : {&routes, &repairs, &orders}) {
            cout << (t == &orders ? "angle"
                     : t->special ? "recovery"
                                  : "endgame")
                 << " keys=" << t->table.size() << " required=" << t->used.size()
                 << " signed_rotations=" << t->count << " physical=" << t->expanded
                 << " interior=" << t->interior << '\n';
            need(t->table.size() == t->used.size(), "unused table entry");
        }
        cout << "All reachable branches and every signed rotation passed.\n";
        if (!body.share) {
            need(total.expanded == body.lookups && body.memo.empty() && body.hits == 0,
                 "shared visit during full expansion");
            cout << "visits=" << body.lookups << " leaves=" << body.payments + body.pruned
                 << " depth=" << total.depth << '\n';
        }
    } catch (const exception &e) {
        cerr << "Audit failed: " << e.what() << '\n';
        return 1;
    }
}
