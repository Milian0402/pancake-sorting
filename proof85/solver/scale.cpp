#include "cyclic.hpp"
#include "pancakes.h"
#include "traverse.hpp"
#include "quick_replay.hpp"
#include <new>

namespace pancake {
bool valid(const int *p, int n);
bool replay(const int *p, int n, const int *word, int count);
namespace scale {
bool verify(const int *p, int n, const int *word, int count) {
    // At small sizes do a completely independent replay on a plain array.
    if (n <= 4096)
        return replay(p, n, word, count);
    Stack check(p, n);
    for (int j = 0; j < count; ++j) {
        if (word[j] < 2 || word[j] > n)
            return false;
        check.turn(word[j]);
    }
    return check.sorted();
}

Word propose(const Book &book, const int *p, int n, int samples, Counters &c) {
    int m = quick::activePrefix(p, n);
    if (!m)
        return {};
    if (samples >= 0 && m >= 8 && !p[0] && m % 4 == 0 && std::abs(p[1] - m / 2) == 1) {
        int j = 1, x = p[1];
        while (j < m && p[j] == x) {
            x = (x + p[1]) % m;
            ++j;
        }
        if (j == m) {
            Word w(m + 1);
            ensure(halfStride(m, p[1], w.data()) == m + 1);
            return w;
        }
    }
    return Runner(book, p, samples >= 0 ? m : n, c).solve(samples);
}
} // namespace scale
} // namespace pancake

struct pancake_book {
    const pancake::scale::Book data;
    explicit pancake_book(const char *path) : data(path) {}
};

extern "C" struct pancake_book *pancake_open(const char *directory) {
    if (!directory || !*directory)
        return nullptr;
    try {
        return new pancake_book(directory);
    } catch (...) {
        return nullptr;
    }
}
extern "C" void pancake_close(struct pancake_book *book) {
    delete book;
}
extern "C" int pancake_scale_cap(int n) {
    if (n < 0 || n > pancake::scale::scaleLimit)
        return PANCAKE_RANGE;
    return pancake::scale::cap(n);
}
extern "C" int pancake_scale_check(const int *input, int n, const int *word, int count) {
    if (pancake_scale_cap(n) < 0 || count < 0 || (n && !input) || (count && !word))
        return 0;
    try {
        return pancake::valid(input, n) && pancake::scale::verify(input, n, word, count);
    } catch (...) {
        return 0;
    }
}
extern "C" int pancake_scale(const struct pancake_book *book, const int *input, int n, int samples,
                             int *out, int capacity, struct pancake_steps *steps) {
    using namespace pancake::scale;
    const int limit = pancake_scale_cap(n);
    if (limit < 0 || capacity < limit)
        return PANCAKE_RANGE;
    if (!book || (n && !input) || (limit && !out) || samples < -1 || samples > 64)
        return PANCAKE_INVALID;
    try {
        if (!pancake::valid(input, n))
            return PANCAKE_INVALID;
        Counters c;
        auto w = propose(book->data, input, n, samples, c);
        if (int(w.size()) > limit || !pancake::quick::verify(input, n, w.data(), int(w.size())))
            return PANCAKE_INTERNAL;
        if (!w.empty())
            std::copy(w.begin(), w.end(), out);
        if (steps)
            *steps = {c.episodes, c.lookups, c.closings, c.exact, c.joins, c.setups};
        return int(w.size());
    } catch (const std::bad_alloc &) {
        return PANCAKE_RANGE;
    } catch (...) {
        return PANCAKE_INTERNAL;
    }
}
