#pragma once
#include "finish.hpp"
#include "limits.hpp"
#include "rope.hpp"
#include <cstdint>
#include <fstream>
#include <map>
#include <string>
#include <vector>

// The files are the same byte strings as the short Lean build. This code
// decodes a *path* at run time. The Lean proof checks every path.
namespace pancake::scale {
using Word = std::vector<int>;
using View = std::vector<Piece>;

struct Reader {
    const std::string &bytes;
    size_t i;
    int digit() {
        int d = bytes.at(i++) - 33;
        ensure(0 <= d && d < 94);
        return d;
    }
    int number(int width) {
        int64_t value = 0, step = 1;
        for (int j = 0; j < width; ++j) {
            value += step * digit();
            step *= 94;
        }
        ensure(value <= INT32_MAX);
        return int(value);
    }
    Word word() {
        int len = digit(), width = 1;
        if (len == 93) {
            width = 2;
            len = number(2);
        }
        Word codes(len);
        for (auto &k : codes)
            k = number(width);
        return codes;
    }
    int child(int pos, int previous) {
        int n = number(2);
        ensure(0 <= pos && pos < n);
        i += 5 * pos;
        int pc = number(5);
        ensure(pc < previous);
        return pc;
    }
};

inline std::string readBytes(const std::string &filename) {
    std::ifstream f(filename, std::ios::binary | std::ios::ate);
    auto size = f.tellg();
    ensure(size > 0 && size < INT32_MAX);
    std::string data(static_cast<size_t>(size), 0);
    f.seekg(0);
    ensure(bool(f.read(data.data(), size)));
    return data;
}

// The root has path ID zero. Each other path takes one step from an
// earlier ID. The checker verifies every possible response. The runtime
// computes only the response for the current stack.
struct LocalPlan {
    std::string data;
    int root, depth;
    std::vector<std::pair<int, int>> steps;

    LocalPlan(const std::string &filename, int paths) : data(readBytes(filename)) {
        Reader r{data, 0};
        int count = r.number(3);
        ensure(count == paths);
        root = r.number(5);
        depth = r.digit();
        std::map<uint64_t, int> ids;
        for (int i = 0; i < count; ++i) {
            uint64_t key = 0, place = 1;
            for (int j = 0; j < 8; ++j) {
                key += place * r.digit();
                place *= 94;
            }
            if (i == 0) {
                ensure(key == 1);
                steps.emplace_back(-1, -1);
            } else
                steps.emplace_back(ids.at(key / 4), int(key % 4));
            ensure(ids.emplace(key, i).second);
        }
        data.erase(0, r.i);
        ensure(depth > 0 && root >= 0 && size_t(root) < data.size());
    }
};

struct Book {
    LocalPlan debut, gain;
    std::string body;
    int main;
    using Table = std::map<Word, std::vector<Word>>;
    Table table, rescues;
    explicit Book(const std::string &folder)
        : debut(folder + "/debut.txt", debutPaths), gain(folder + "/gain.txt", gainPaths),
          body(readBytes(folder + "/tree.txt")), main(bodyAddress) {
        ensure(main >= 0 && size_t(main) < body.size());
        table = load(folder + "/routes.txt", false);
        rescues = load(folder + "/rescue.txt", true);
    }
    static Table load(const std::string &filename, bool special) {
        Table result;
        std::ifstream routes(filename);
        ensure(bool(routes));
        std::string line;
        while (std::getline(routes, line)) {
            std::vector<Word> words(1);
            // The serialisation uses Unicode scalars 65+k. Long
            // patterns can require two UTF-8 bytes for a single symbol.
            for (size_t i = 0; i < line.size(); ++i) {
                unsigned c = static_cast<unsigned char>(line[i]);
                if (c >= 128) {
                    ensure(c >= 194 && c <= 223);
                    unsigned tail = static_cast<unsigned char>(line.at(++i));
                    ensure((tail & 192) == 128);
                    c = (c - 192) * 64 + tail - 128;
                }
                if (c == ',')
                    words.emplace_back();
                else {
                    ensure(c >= 65);
                    words.back().push_back(c - 65);
                }
            }
            auto key = words.front();
            words.erase(words.begin());
            ensure(!key.empty());
            if (special)
                ensure(key.front() > 0 && size_t(key.front()) < key.size() &&
                       size_t(key.front()) == words.size());
            else
                ensure(words.size() == 2 * key.size());
            ensure(result.emplace(std::move(key), std::move(words)).second);
        }
        ensure(!result.empty());
        return result;
    }

    // A word that assembles a single cyclic run also determines a signed
    // order of the original pieces. Select the corresponding linear finish
    // for the break at zero. That break can split an arbitrarily long piece.
    Word ending(const View &view, const Word &cmd, int n, int orientation) const {
        Word sizes, signs;
        View parts;
        for (auto t : view) {
            sizes.push_back(int(!t.hole()));
            if (!t.hole()) {
                signs.push_back(3 * int(parts.size()) + int(t.len != 1));
                parts.push_back(t);
            } else
                ensure(t.len == 0);
        }
        for (int op : cmd) {
            int k = op / 2;
            if (op % 2) {
                ensure(k + 1 < int(sizes.size()));
                sizes[k] += sizes[k + 1];
                sizes.erase(sizes.begin() + k + 1);
            } else {
                ensure(k <= int(sizes.size()));
                int num = 0;
                for (int j = 0; j < k; ++j)
                    num += sizes[j];
                flipSigns(signs, num);
                std::reverse(sizes.begin(), sizes.begin() + k);
            }
        }
        return endingFromKey(parts, n, orientation, std::move(signs));
    }
    static void flipSigns(Word &signs, int k) {
        ensure(0 <= k && k <= int(signs.size()));
        std::reverse(signs.begin(), signs.begin() + k);
        for (int j = 0; j < k; j++) {
            if (signs[j] % 3 == 1)
                ++signs[j];
            else if (signs[j] % 3 == 2)
                --signs[j];
        }
    }

    Word endingFromKey(const View &parts, int n, int orientation, Word signs) const {
        const auto &routes = table.at(signs);
        if (orientation < 0)
            flipSigns(signs, int(signs.size()));
        return translate(parts, n, signs, routes, orientation < 0 ? int(signs.size()) : 0,
                         int(signs.size()));
    }
    static Word translate(const View &parts, int n, const Word &signs,
                          const std::vector<Word> &routes, int offset, int count) {
        ensure(count >= 0 && count <= int(signs.size()));
        for (int i = 0; i < count; ++i) {
            int code = signs[i], x = code / 3;
            auto current = parts.at(x);
            bool back = code % 3 == 2;
            if (back)
                current.invert(n);
            ensure(current.dir >= 0);
            int lead = (n - current.first) % n;
            if (lead >= current.len)
                continue;
            Word lengths;
            for (int j = 0; j < int(parts.size()); ++j) {
                int s = parts[j].len;
                if (j == x && s > 1) {
                    int len = back ? s - lead : lead;
                    lengths.push_back(len);
                    lengths.push_back(s - len);
                } else
                    lengths.push_back(s);
            }
            Word result;
            const auto &choices = routes.at(i + offset);
            for (int k : choices) {
                ensure(k >= 0 && k <= int(lengths.size()));
                int r = 0;
                for (int j = 0; j < k; ++j)
                    r += lengths[j];
                result.push_back(r);
                std::reverse(lengths.begin(), lengths.begin() + k);
            }
            return result;
        }
        throw std::logic_error("missing linear break");
    }

    // The target label cycle cuts the first group at zero. Once the
    // direction and anchor are known, they fix every sign and offset.
    Word rescueFromKey(const View &parts, int n, int count, const Word &signs) const {
        ensure(count > 0 && count <= int(signs.size()));
        int next = -1;
        bool found = false;
        for (int j = 0; j < int(signs.size()); ++j) {
            int code = signs[j];
            auto u = parts.at(code / 3);
            if (code % 3 == 2)
                u.invert(n);
            if (u.dir < 0 || (next >= 0 && next != u.first))
                return {};
            if (j < count && (n - u.first) % n < u.len)
                found = true;
            next = (u.last(n) + 1) % n;
        }
        if (!found)
            return {};
        Word key{count};
        key.insert(key.end(), signs.begin(), signs.end());
        auto it = rescues.find(key);
        if (it == rescues.end())
            return {};
        return translate(parts, n, signs, it->second, 0, count);
    }

    // Exact signed distance on the collapsed pieces. Split at most one
    // cyclic piece across the boundary between the last and first label.
    // Preserve the supplied boundaries, even when two more pieces happen
    // to be adjacent. Keeping a longer block intact could cost a flip.
    static bool directEnd(const View &runs, int n, int budget, Word &out) {
        int length[6], first[6], m = 0;
        Pattern p;
        auto emit = [&](int a, int size, int dir) {
            if (!size)
                return;
            ensure(m < 6 && size > 0 && a >= 0 && a < n);
            first[m] = a;
            length[m] = size;
            p.digits[m] = size == 1 ? 0 : dir > 0 ? 1 : 2;
            ++m;
        };
        for (auto t : runs) {
            const int size = std::min(t.len, t.dir < 0 ? t.first + 1 : n - t.first);
            emit(t.first, size, t.dir);
            emit(t.dir < 0 ? n - 1 : 0, t.len - size, t.dir);
        }
        for (int i = 0; i < m; ++i)
            for (int j = 0; j < m; ++j)
                if (first[j] < first[i])
                    p.digits[i] += 3;
        for (int d = 0;; ++d) {
            int k = tables::next(tables::intervals[m], p.index<true>(m));
            if (!k)
                return true;
            if (d == budget)
                return false;
            ensure(k <= m);
            int size = 0;
            for (int j = 0; j < k; ++j)
                size += length[j];
            ensure(size >= 2);
            out.push_back(size);
            p.turn<true>(k);
            std::reverse(length, length + k);
        }
    }

    // Any suffix that works is enough. Visiting each incoming cut avoids
    // loading the much larger lookup table used to prove existence in Lean.
    Word earlier(const View &parts, int n, Piece split) const {
        const int base = split.dir < 0 ? split.last(n) : split.first;
        std::vector<std::pair<int, int>> ordered;
        for (int i = 0; i < int(parts.size()); ++i) {
            auto t = parts[i];
            const int x = t.dir < 0 ? t.last(n) : t.first;
            ordered.emplace_back((x - base + n) % n, 3 * i + (t.len == 1 ? 0 : t.dir < 0 ? 2 : 1));
        }
        std::sort(ordered.begin(), ordered.end());
        Word signs;
        int count = 0;
        for (auto [position, code] : ordered) {
            if (position < split.len)
                ++count;
            signs.push_back(code);
        }
        return rescueFromKey(parts, n, count, signs);
    }

    using Sheet = std::vector<View>;
    static View flatten(const Sheet &groups) {
        View pieces;
        for (const auto &g : groups)
            pieces.insert(pieces.end(), g.begin(), g.end());
        return pieces;
    }

    static Sheet disclose(Stack &stack, const View &source, int n) {
        Sheet groups;
        int pos = 0;
        for (auto t : source) {
            View g;
            if (!t.hole()) {
                g.push_back(t);
                pos += t.len;
            } else {
                int stop = pos + t.len;
                while (pos < stop) {
                    auto [i, run] = stack.at(pos);
                    ensure(i == pos && run.len > 0 && i + run.len <= stop);
                    g.push_back(run);
                    pos += run.len;
                }
            }
            groups.push_back(std::move(g));
        }
        ensure(pos == n);
        return groups;
    }

    Word windDown(Sheet groups, const Word &cmd, int n, const Word &prefix, int budget) const {
        std::vector<View> before;
        for (int op : cmd) {
            int k = op / 2;
            if (op % 2 == 0) {
                before.push_back(flatten(groups));
                ensure(k <= int(groups.size()));
                std::reverse(groups.begin(), groups.begin() + k);
                for (int j = 0; j < k; j++) {
                    auto &g = groups[j];
                    std::reverse(g.begin(), g.end());
                    for (auto &t : g)
                        t.invert(n);
                }
            } else {
                auto &a = groups.at(k);
                auto &b = groups.at(k + 1);
                ensure(a.size() == 1 && b.size() == 1);
                int y = b[0].first;
                Piece &t = a[0];
                if (!t.dir)
                    t.dir = (t.first + 1) % n == y ? 1 : -1;
                t.len += b[0].len;
                ensure(t.last(n) == b[0].last(n));
                groups.erase(groups.begin() + k + 1);
            }
        }
        ensure(before.size() == prefix.size() && int(prefix.size()) <= budget);
        View runs = flatten(groups);
        Word result = prefix;
        if (directEnd(runs, n, budget - int(prefix.size()), result))
            return result;

        for (auto t : runs) {
            int low = t.dir < 0 ? t.last(n) : t.first;
            if ((n - low) % n >= t.len)
                continue;
            for (int j = int(before.size()) - 1; j >= 0; --j) {
                Word alt = earlier(before[j], n, t);
                if (alt.empty() || j + int(alt.size()) > budget)
                    continue;
                result.resize(j);
                result.insert(result.end(), alt.begin(), alt.end());
                return result;
            }
        }
        throw std::logic_error("missing endgame repair");
    }
};
} // namespace pancake::scale
