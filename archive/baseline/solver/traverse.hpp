#pragma once
#include "book.hpp"
#include "dozen.hpp"
#include "limits.hpp"

namespace pancake::scale {
// A bounded number of view operations per episode. The proof uses
// A per singleton, B per other run and C per flip.
inline int weight(Summary x) { return B * x.runs - (B - A) * x.singles; }

struct Counters {
    int episodes = 0, lookups = 0, closings = 0, exact = 0;
    int joins = 0, setups = 0, openers = 0, boosts = 0, probes = 0;
};

class Runner {
    const Book &book;
    int n, limit;
    Stack stack;
    Word result;
    Counters &counts;
    void play(int k) {
        if (k < 2)
            return;
        stack.turn(k);
        if (!result.empty() && result.back() == k)
            result.pop_back();
        else
            result.push_back(k);
    }
    static int span(const View &view, int j) {
        ensure(j >= 0 && j <= int(view.size()));
        int count = 0;
        for (int i = 0; i < j; ++i)
            count += view[i].len;
        return count;
    }
    int reveal(View &view, int j, bool bottom) {
        Piece &slot = view.at(j);
        ensure(slot.hole());
        int len = slot.len;
        if (!len) {
            view.erase(view.begin() + j);
            return 0;
        }
        int start = span(view, j);
        const auto [pos, t] = stack.at(start + (bottom ? len - 1 : 0));
        ensure(bottom ? pos + t.len == start + len : pos == start);
        ensure(len >= t.len);
        slot.len -= t.len;
        view.insert(view.begin() + j + bottom, t);
        return t.len == 1 ? 1 : 2;
    }
    int expose(View &view, int target, int ix) {
        const auto [pos, t] = stack.locate(target);
        int start = 0;
        for (int i = 0; i < int(view.size()); i++) {
            int end = start + view[i].len;
            if (view[i].hole()) {
                if (start <= pos && pos < end) {
                    ensure(pos + t.len <= end);
                    ensure(target == t.first || target == t.last(n));
                    view[i].len = pos - start;
                    view.insert(view.begin() + i + 1, {t, Piece{-1, end - pos - t.len, 0}});
                    return ix + (t.len == 1 ? 0 : (target == t.first ? 1 : 2));
                }
                ix += 3;
            }
            start = end;
        }
        throw std::logic_error("target outside hidden runs");
    }

    // Work on a view until the selected path is known. A probe has
    // no physical effect. Merging adjacent tiles is itself free.
    void execute(View &v, const Word &cmd, Word *word) const {
        for (int op : cmd) {
            int k = op / 2;
            if (op % 2 == 0) {
                int len = span(v, k);
                if (word)
                    word->push_back(len);
                std::reverse(v.begin(), v.begin() + k);
                for (int j = 0; j < k; j++)
                    v[j].invert(n);
            } else {
                Piece &t = v.at(k);
                Piece u = v.at(k + 1);
                ensure(!t.hole() && !u.hole() && stack.near(t.last(n), u.first));
                if (!t.dir)
                    t.dir = stack.direction(t.first, u.first);
                t.len += u.len;
                ensure(t.last(n) == u.last(n));
                v.erase(v.begin() + k + 1);
            }
        }
    }

    static int visible(const View &v) {
        int value = 0;
        for (auto t : v)
            if (!t.hole())
                value += t.len == 1 ? A : B;
        return value;
    }
    void pay(const View &view, const Word &cmd) {
        View after = view;
        Word word;
        execute(after, cmd, &word);
        if (result.size() + word.size() + 4 > size_t(limit)) {
            for (auto t : after)
                if (t.len == n && !t.hole()) {
                    word = book.ending(view, cmd, n, t.dir);
                    ++counts.exact;
                    break;
                }
        } else if (result.size() + word.size() + 10 > size_t(limit)) {
            const int w = weight(stack.state()) - visible(view) + visible(after);
            if (w <= 46 && int(result.size() + word.size()) + reserve(w) > limit) {
                word = book.windDown(Book::disclose(stack, view, n), cmd, n, word,
                                     limit - int(result.size()));
                ++counts.exact;
            }
        }
        for (int k : word)
            play(k);
    }
    void project(View &view, const Word &cmd) {
        View smaller;
        size_t used = 0;
        for (int k : cmd) {
            if (!k) {
                if (used < view.size())
                    smaller.push_back(view[used++]);
            } else {
                int len = 0;
                for (int j = 1; j < k && used < view.size(); j++)
                    len += view[used++].len;
                smaller.push_back({-1, len, 0});
            }
        }
        smaller.insert(smaller.end(), view.begin() + used, view.end());
        view.swap(smaller);
    }
    int neighbor(int x, int step) const { return (x + n + step) % n; }
    int ask(View &view, const Word &test, const Word &last) {
        auto paths = view;
        execute(paths, test, nullptr);
        Piece origin = paths.at(0);
        ensure(!origin.hole());
        if (origin.len == n) {
            ++counts.closings;
            View reduced;
            for (auto t : view)
                if (!t.hole())
                    reduced.push_back(t);
            pay(reduced, last);
            return -1;
        }
        int target = neighbor(origin.first, origin.dir ? -origin.dir : 1);
        int other = origin.dir ? target : neighbor(origin.first, -1);
        int ix = 0;
        for (size_t j = 1; j < paths.size(); ++j) {
            auto t = paths[j];
            if (t.hole())
                continue;
            if (t.first == target || t.first == other)
                return ix;
            ++ix;
            if (t.len > 1) {
                int end = t.last(n);
                if (end == target || end == other)
                    return ix;
                ++ix;
            }
        }
        return expose(view, target, ix);
    }
    // Only directed contacts already queried are used in branch numbering.
    // The full stack may contain further contacts.
    bool local(const LocalPlan &plan, int root, bool initial) {
        const auto [pos, t] = stack.locate(root);
        if (t.len != 1)
            return false;
        View view;
        view.reserve(40);
        if (!initial)
            view.push_back({-1, pos, 0});
        else
            ensure(!pos);
        view.push_back(t);
        view.push_back({-1, n - 1 - pos, 0});
        std::vector<std::pair<int, int>> labels{{0, root}}, links;
        labels.reserve(32);
        links.reserve(32);
        auto lookup = [&](int name) {
            for (auto p : labels)
                if (p.first == name)
                    return p.second;
            throw std::logic_error("missing path parent");
        };
        int pc = plan.root;
        for (int depth = 0; depth < plan.depth; ++depth) {
            ++counts.lookups;
            Reader r{plan.data, size_t(pc)};
            int op = r.digit();
            if (op == 0) {
                Word w;
                int before = weight(stack.state());
                execute(view, r.word(), &w);
                ensure(w.size() <= size_t(initial ? 10 : localTurns));
                for (int k : w)
                    play(k);
                ensure(before - weight(stack.state()) >= int(C * w.size()) + (initial ? 6 : 1));
                return true;
            }
            int j = r.number(2);
            const auto [parent, d] = plan.steps.at(j);
            int x = lookup(parent), child = 0;
            if (op == 2) {
                int gap = r.digit();
                ensure(d == 2 || d == 3);
                bool bottom = d == 3;
                ensure(view.at(gap + (bottom ? 1 : -1)).first == x);
                child = reveal(view, gap, bottom);
                if (child == 2)
                    return false;
                if (child)
                    labels.emplace_back(j, view.at(gap + bottom).first);
            } else {
                ensure(op == 1 && (d == 0 || d == 1));
                int y = neighbor(x, d == 0 ? 1 : -1);
                int other = -1;
                for (auto [a, b] : links) {
                    if (d)
                        std::swap(a, b);
                    ensure(a != x);
                    if (b == x)
                        other = a;
                }
                bool seen = false;
                for (auto u : view)
                    if (!u.hole() && u.first != x && u.first != other) {
                        bool ok = true;
                        for (auto link : links)
                            if ((d ? link.first : link.second) == u.first) {
                                ok = false;
                                break;
                            }
                        if (!ok)
                            continue;
                        if (u.first == y) {
                            seen = true;
                            break;
                        }
                        ++child;
                    }
                if (!seen) {
                    auto [where, piece] = stack.locate(y);
                    if (piece.len != 1)
                        return false;
                    int at = 0;
                    bool exposed = false;
                    for (int i = 0; i < int(view.size()); ++i) {
                        auto v = view[i];
                        if (v.hole()) {
                            if (at <= where && where < at + v.len) {
                                view[i].len = where - at;
                                view.insert(view.begin() + i + 1,
                                            {piece, Piece{-1, at + v.len - where - 1, 0}});
                                exposed = true;
                                break;
                            }
                            ++child;
                        }
                        at += v.len;
                    }
                    ensure(exposed);
                    labels.emplace_back(j, y);
                }
                if (d)
                    links.emplace_back(y, x);
                else
                    links.emplace_back(x, y);
            }
            pc = r.child(child, pc);
        }
        throw std::logic_error("incomplete local plan");
    }

    // Test only the path actually needed for a candidate. An unsuccessful
    // probe has performed no reversal, so it is safe to try another label.
    void begin() {
        if (stack.state().singles == n) {
            ensure(local(book.debut, stack.state().first, true));
            ++counts.openers;
        }
        int remaining = rounds(n);
        int start = 0;
        while (int(result.size()) + reserve(weight(stack.state())) > limit) {
            ensure(remaining > 0 && stack.state().runs > 1);
            --remaining;
            bool found = false;
            start = (start + int(next() % n)) % n;
            for (int j = 0; j < n; ++j) {
                ++counts.probes;
                if (local(book.gain, (start + j) % n, false)) {
                    found = true;
                    ++counts.boosts;
                    break;
                }
            }
            ensure(found);
        }
    }

    void episode() {
        int pc = book.main;
        const auto &data = book.body;
        View view;
        view.reserve(64);
        view.push_back({-1, n, 0});
        for (int depth = 0; depth < 1024; ++depth) {
            ++counts.lookups;
            Reader r{data, size_t(pc)};
            int op = r.digit(), next = 0;
            if (op == 0) {
                pay(view, r.word());
                return;
            }
            if (op == 2) {
                int pos = r.number(2);
                bool bottom = r.digit();
                next = reveal(view, pos, bottom);
            } else if (op == 3) {
                auto test = r.word();
                auto last = r.word();
                next = ask(view, test, last);
                if (next < 0)
                    return;
            } else if (op == 4) {
                project(view, r.word());
            } else
                throw std::logic_error("unreachable branch");
            pc = r.child(next, pc);
        }
        throw std::logic_error("certificate depth");
    }

    void finish() {
        ensure(stack.state().runs == 1);
        if (stack.sorted())
            return;
        if (stack.at(0).second.dir < 0)
            play(n);
        int k = (n - stack.state().first) % n;
        if (k) {
            play(k);
            play(n);
            play(n - k);
        }
    }

    // A cut just before the first element of another run adds a
    // cyclic adjacency without breaking any existing one. Its new top
    // is the right endpoint of the preceding run.
    int direct(int skip = 0) {
        auto head = stack.state();
        int dir = head.prefix > 1 ? stack.direction(head.first, stack.label(1)) : 0;
        for (int d : {1, -1}) {
            if (d == dir)
                continue;
            int target = neighbor(head.first, d);
            const auto [pos, run] = stack.locate(target);
            if (pos >= 2 && run.first == target && pos != skip)
                return pos;
        }
        return 0;
    }

    bool directMove() {
        int f = direct();
        if (!f)
            return false;
        // A greedy turn is optional. Only keep it when it leaves the
        // full reserve for the smaller stack, including its endgame.
        int old = stack.state().runs;
        if (old <= 6) {
            stack.turn(f);
            const int cost = reserve(weight(stack.state()));
            stack.turn(f);
            if (int(result.size()) + 1 + cost > limit)
                return false;
        }
        play(f);
        ensure(stack.state().runs < old);
        ++counts.joins;
        return true;
    }

    unsigned seed = 229143;
    unsigned next() {
        seed ^= seed << 13;
        seed ^= seed >> 17;
        seed ^= seed << 5;
        return seed;
    }

    // Sample one-cut setups and follow each with a string of guaranteed
    // joins. Roll back every trial and accept only a complete funded path.
    bool setup(int samples) {
        const auto start = stack.state();
        Word best, trial;
        for (int j = 0; j < samples; ++j) {
            int target = j < 2 ? neighbor(start.first, 1 - 2 * j) : int(next() % n);
            auto [pos, run] = stack.locate(target);
            int k = pos + run.len;
            if (k < 2 || (j < 2 && !pos))
                continue;
            trial.clear();
            trial.push_back(k);
            stack.turn(k);
            for (int step = 0; step < 40 && stack.state().runs > 1; ++step) {
                int f = direct();
                if (!f)
                    break;
                trial.push_back(f);
                stack.turn(f);
            }
            const auto z = stack.state();
            if (trial.size() > best.size() && start.runs > z.runs &&
                int(result.size() + trial.size()) + reserve(weight(z)) <= limit)
                best = trial;
            for (auto it = trial.rbegin(); it != trial.rend(); ++it)
                stack.turn(*it);
            if (best.size() >= 7)
                break;
        }
        if (best.empty())
            return false;
        for (int k : best)
            play(k);
        ++counts.setups;
        counts.joins += int(best.size()) - 1;
        return true;
    }

  public:
    Runner(const Book &b, const int *p, int size, Counters &c)
        : book(b), n(size), limit(cap(size)), stack(p, size), counts(c) {}
    Word solve(int samples = -1) {
        if (stack.sorted())
            return {};
        if (n <= 12 || 2 * n - 10 <= limit) {
            // Place maxima above the exact twelve-label solver while this meets the cap.
            // Their total cost is bounded by the certified small-size cap.
            Word p(n);
            for (int i = 0; i < n; ++i)
                p[i] = stack.label(i);
            for (int size = n; size > 12; --size) {
                if (p[size - 1] == size - 1)
                    continue;
                int a = int(std::find(p.begin(), p.begin() + size, size - 1) - p.begin()) + 1;
                ensure(a <= size);
                if (a > 1) {
                    result.push_back(a);
                    std::reverse(p.begin(), p.begin() + a);
                }
                result.push_back(size);
                std::reverse(p.begin(), p.begin() + size);
            }
            int word[24];
            int d = tables::dozen(p.data(), std::min(n, 12), word, limit - int(result.size()));
            ensure(0 <= d && int(result.size()) + d <= limit);
            result.insert(result.end(), word, word + d);
            return result;
        }
        begin();
        while (stack.state().runs > 1) {
            if (samples >= 0 && directMove())
                continue;
            if (samples > 0 && setup(samples))
                continue;
            const int w = weight(stack.state());
            auto size = int(result.size());
            episode();
            ++counts.episodes;
            int gain = w - weight(stack.state());
            ensure((gain > 0 && gain >= C * (int(result.size()) - size)) || stack.sorted());
        }
        finish();
        ensure(stack.sorted() && int(result.size()) <= limit);
        return result;
    }
};
} // namespace pancake::scale
