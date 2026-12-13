#pragma once
#include "checkpoint.hpp"
namespace pancake {
namespace search {
// These weights only break ties and choose which partial paths to keep.
// The width increases as the number of unmade contacts falls.
struct Policy {
    int width, seed, flexibility, directBonus, multiple, jitter, sample;
    int earlyWidth, earlyThrough, stallPercent, stallMargin;
    int midWidth, midThrough, escapePercent;
};
inline constexpr Policy fast{24, 12, 16, 96, -12, 4, 32, 12, 68, 160, 12, 11, 75, 80};
inline constexpr Policy orbitPolicy{12, 12, 16, 132, 0, 40, 13, 8, 55, 160, 28, 12, 68, 118};
inline constexpr Policy widePolicy{60, 38, 20, 135, -12, 1, 32, 24, 72, 160, 0, 24, 72, 65};

template <class T, int N, int S>
// Every member of a layer has used the same number of flips. Lower g
// counts fewer remaining gaps, including the contact with the fixed plate n.
// The singleton term in the ranking preserves further choices. Scores
// affect pruning only. No ranking is used to certify a word.
int searchBeam(const int *input, int n, int cap, const Policy &policy, int *out) {
    const auto [width, seed, flexibility, directBonus, multiple, jitter, sample, early, shrink,
                when, diff, mid, later, escape] = policy;
    constexpr int gapCost = 120;
    if (n < 2 || width < 1 || width > 64 || cap < 0 || jitter <= 0 || sample < 0 || escape > 200)
        return -1;
    Random rnd{(U(seed) + 1) * 0x9E3779B185EBCA87ULL};
    unique_ptr<T[]> arena(new T[size_t(4) * width * (n + 1)]);
    struct Entry : State<T, N, S> {
        int merit;
    };
    Entry curbuf[64], nextbuf[64];
    auto *cur = curbuf, *next = nextbuf;
    auto &r = cur[0];
    r.a = arena.get();
    r.b = r.a + n + 1;
    unique_ptr<T[]> finishBuffer(new T[n + 1]);
    for (int j = 0; j < n; ++j) {
        int x = input[j];

        r.a[j] = T(x);
        r.b[x] = T(j);
    }
    r.a[n] = r.b[n] = T(n);
    r.g = r.s = r.last = r.ancestor = 0;
    for (int j = 0; j < n; ++j)
        if (!linked(r.a[j], r.a[j + 1])) {
            ++r.g;
            r.s += (j == 0 || !linked(r.a[j], r.a[j - 1]));
        }
    if (!r.g)
        return 0;
    if (r.g > cap)
        return -1;
    r.merit = gapCost * r.g - flexibility * r.s;
    int count = 1, initial = r.g;
    unique_ptr<U[]> choices(new U[width * (8 + sample)]);
    unique_ptr<unsigned[]> trace(new unsigned[size_t(cap + 1) * width]);
    // A compact parent table avoids copying each partial path.
    auto emit = [&](int row, int depth, const int *tail, int tlen) {
        for (int t = depth; t > 0; --t) {
            auto e = trace[t * policy.width + row];
            out[t - 1] = e & 0xfffff;
            row = e >> 20;
        }
        if (tlen)
            copy(tail, tail + tlen, out + depth);
        return depth + tlen;
    };
    int best = -1;
    for (int d = 1; d <= cap; ++d) {
        Layer<T, N, S> checkpoint(arena.get(), width, n, d);
        const int stage = checkpoint.stage;
        int base = cur[0].g;
        if (base <= 10) {
            int lower = cap + 1;
            for (int i = 0; i < count; ++i) {
                const auto &q = cur[i];
                if (q.g + d - 1 > cap)
                    continue;
                lower = min(lower, q.g + d - 1);
                if (q.g > 6)
                    continue;
                int tmp[24];
                auto a = q.a;
                if (stage) {
                    copy_n(a, n + 1, finishBuffer.get());
                    a = finishBuffer.get();
                    for (int t = 0; t < stage; ++t)
                        reverse(a, a + q.cuts[t]);
                }
                int tail = pancake::tables::finish(a, n, tmp, min(24, cap - d + 1));
                if (tail >= 0) {
                    best = emit(i, d - 1, tmp, tail);
                    cap = best - 1;
                }
            }
            if (best >= 0 && lower > cap)
                return best;
        }
        // Save most of the width for late layers.
        int progress = (initial - base) * 100 / initial;
        int target = progress < shrink ? early : (progress < later ? mid : width);
        int w = min(width, max(1, target));
        int stalled[64], sc = 0, threshold = 2147483647;
        U *list = choices.get();
        int len = 0;
        for (int i = 0; i < count; ++i) {
            const auto &q = cur[i];
            auto f = q.view(stage);
            if (q.g + d - 1 > cap)
                continue;
            int x = f.a(0), start = len;
            for (int y : {x - 1, x + 1})
                if (y >= 0) {
                    int k = f.b(y);
                    int outside = f.outside(x, y, n);
                    if (k < 2 || outside == k - 1)
                        continue;
                    int lost = !linked(x, f.a(1)) + (k < n && outside != k + 1);
                    int score = q.merit - gapCost + flexibility * lost -
                                f.next(k, n, directBonus, multiple) + rnd.uniform(jitter);
                    list[len++] = pack(score, i, k, 1, lost);
                }
            if ((len == start || q.g <= 3) && q.g + d <= cap) {
                threshold = min(threshold, q.merit);
                stalled[sc++] = i;
            }
        }
        // Keep a small number of unproductive cuts available when direct
        // moves are scarce. This lets paths escape a local minimum.
        if (sc && len <= w * when / 100) {
            int budget = max(w * escape / 100, 2 * (w - len));
            for (int j = 0; j < sc && budget > 0; ++j) {
                int i = stalled[j];
                const auto &q = cur[i];
                if (q.merit > threshold + diff)
                    continue;
                int left = min(sample, budget), k = 2 + rnd.uniform(n - 1);
                auto f = q.view(stage);
                int x = f.a(0);
                for (int t = 0; t < n - 1 && left > 0; ++t) {
                    if (q.last != k && !linked(f.a(k - 1), f.a(k)) && !linked(x, f.a(k))) {
                        int look = f.next(k, n, directBonus, multiple);
                        if (look || left + 1 >= sample || len < w) {
                            int score = q.merit - look + rnd.uniform(jitter);
                            list[len++] = pack(score, i, k, 0, 0);
                            --left;
                            --budget;
                        }
                    }
                    if (++k > n)
                        k = 2;
                }
            }
        }
        if (!len)
            return best;
        if (len > w) {
            nth_element(list, list + w, list + len);
        }
        count = min(len, w);
        for (int j = 0; j < count; ++j) {
            uint32_t code = uint32_t(list[j]);
            int parent = (code >> 20) & 127, k = code & 0xfffff;
            const auto &q = cur[parent];
            auto &a = next[j];
            a.g = q.g - int((code >> 28) & 1);
            a.s = q.s - int(code >> 29);
            a.last = k;
            a.merit = gapCost * a.g - flexibility * a.s;
            trace[d * width + j] = code & 0x07ffffffu;
            if (!a.g)
                return emit(j, d, nullptr, 0);
            checkpoint.extend(a, q, j, parent, k);
        }
        swap(cur, next);
    }
    return best;
}

template <class T> int beam(const int *p, int n, int cap, const Policy &policy, int *out) {
    if (n <= 320)
        return searchBeam<T, 1, 0>(p, n, cap, policy, out);
    if (n <= 1536)
        return searchBeam<T, 2, 0>(p, n, cap, policy, out);
    if (n <= 2560)
        return searchBeam<T, 2, 2>(p, n, cap, policy, out);
    return searchBeam<T, 3, 2>(p, n, cap, policy, out);
}
} // namespace search
} // namespace pancake
