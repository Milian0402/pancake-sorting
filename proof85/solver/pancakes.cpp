#include "pancakes.h"
#define PANCAKE_QUICK_TABLES
#include "beam.hpp"
#include "cyclic.hpp"
#include "dozen.hpp"
#include "limits.hpp"
#include "previous.hpp"
#include "quick.hpp"
#include <algorithm>
#include <cstdint>
#include <vector>

namespace pancake {

constexpr int maxSize = 200000;

static int checkLabels(const int *p, int n) {
    unsigned char local[256];
    std::unique_ptr<unsigned char[]> storage(n > 256 ? new unsigned char[n] : nullptr);
    unsigned char *seen = n > 256 ? storage.get() : local;
    std::fill_n(seen, n, 0);
    for (int i = 0; i < n; ++i) {
        int x = p[i];
        if (unsigned(x) >= unsigned(n) || seen[x])
            return -1;
        seen[x] = 1;
    }
    return n;
}

int checkedPrefix(const int *p, int n) {
    // A fixed suffix accounts for exactly the labels in that suffix.
    int m = quick::activePrefix(p, n);
    return m ? checkLabels(p, m) : 0;
}

bool valid(const int *p, int n) {
    return checkedPrefix(p, n) >= 0;
}

bool replay(const int *p, int n, const int *word, int count) {
    if (n == 0)
        return count == 0;
    std::vector<int> check(p, p + n);
    for (int j = 0; j < count; ++j) {
        const int k = word[j];
        if (k < 2 || k > n)
            return false;
        std::reverse(check.begin(), check.begin() + k);
    }
    for (int j = 0; j < n; ++j)
        if (check[j] != j)
            return false;
    return true;
}

template <class T>
int candidates(const int *p, int n, int m, int mode, int *out, int limit, int &source) {
    // Deleting an already sorted suffix cannot make any sorting word
    // longer. Reversals touching that suffix project to prefix reversals.
    if (m <= 12) {
        source = EXACT_PREFIX;
        return m <= 9 ? quick::tiny(p, m, out, limit) : tables::dozen(p, m, out, limit);
    }
    int step = (p[1] - p[0] + m) % m;
    bool affine = true;
    int lower = 0;
    for (int j = 1; j < m; ++j) {
        affine &= p[j] - p[j - 1] == step || p[j] - p[j - 1] == step - m;
        lower += std::abs(p[j] - p[j - 1]) != 1;
    }
    ++lower; // the contact with the plate, after dropping the sorted suffix
    if (affine && !p[0] && m + 1 <= limit) {
        const int size = halfStride(m, step, out);
        if (size >= 0) {
            source = EXACT_STRIDE;
            return size;
        }
    }
    // A nonconstant modular progression can end with one correctly placed
    // element. Trimming that element changes the modulus. Search both views.
    bool extended = m < n;
    if (extended) {
        const int stride = (p[1] - p[0] + m + 1) % (m + 1);
        for (int j = 1; j <= m; ++j)
            extended &= p[j] - p[j - 1] == stride || p[j] - p[j - 1] == stride - m - 1;
    }
    // Uniform permutations usually need only the two narrow beams. Long
    // intervals and perturbed strides often profit from trying the inverse
    // and a wider beam. Detect a majority modular step in two linear scans.
    bool wide = mode == PANCAKE_SHORT;
    if (mode == PANCAKE_BALANCED && !affine && !extended) {
        wide = 3 * lower <= m;
        if (!wide) {
            int vote = 0, stride = 0;
            for (int j = 1; j < m; ++j) {
                int diff = p[j] - p[j - 1];
                if (diff < 0)
                    diff += m;
                if (!vote)
                    stride = diff;
                vote += diff == stride ? 1 : -1;
            }
            int hits = 0;
            if (vote)
                for (int j = 1; j < m; ++j) {
                    const int diff = p[j] - p[j - 1];
                    hits += diff == stride || diff == stride - m;
                }
            wide = hits * 2 > m - 1;
        }
    }
    std::vector<int> scratch(limit);
    int *trial = scratch.data();
    int best = limit + 1;
    auto accept = [&](int size, int origin, bool inverse = false) {
        if (size >= 0 && size < best) {
            if (inverse)
                std::reverse_copy(trial, trial + size, out);
            else
                std::copy_n(trial, size, out);
            best = size;
            source = origin;
        }
    };
    if (lower <= 6)
        accept(tables::finish(p, m, trial, limit), INTERVALS);
    if (best > lower)
        accept(search::beam<T>(p, m, limit, search::fast, trial), FORWARD);
    if (best > lower && mode != PANCAKE_SPRINT)
        accept(previous::baseline<T, 12>(p, n, best, trial), PRIOR_FORWARD);
    if (best > lower && (affine || extended || wide)) {
        // A path for the inverse becomes a path for p in reverse order,
        // because each prefix reversal is its own inverse.
        std::vector<int> inv(n);
        for (int i = 0; i < n; ++i)
            inv[p[i]] = i;
        accept(search::beam<T>(inv.data(), m, limit, search::fast, trial), INVERSE, true);
        if (extended) {
            accept(search::beam<T>(p, m + 1, limit, search::fast, trial), FORWARD);
            accept(search::beam<T>(inv.data(), m + 1, limit, search::fast, trial), INVERSE, true);
        }
        for (int size = m; size <= m + int(extended); ++size) {
            if (size == m && !affine)
                continue;
            for (int j = 0; j < 3 && best > lower; ++j) {
                accept(orbit<T>(p, size, limit, trial, j), CYCLIC);
                accept(orbit<T>(inv.data(), size, limit, trial, j), CYCLIC, true);
            }
        }
        if (wide && best > lower) {
            accept(previous::baseline<T, 12>(inv.data(), n, best, trial), PRIOR_INVERSE, true);
            accept(previous::baseline<T, 32>(p, n, best, trial), PRIOR_WIDE);
            accept(previous::baseline<T, 32>(inv.data(), n, best, trial), PRIOR_WIDE, true);
            for (const auto alt : {false, true}) {
                if (best == lower)
                    break;
                const int *input = alt ? inv.data() : p;
                accept(search::beam<T>(input, m, best - 1, search::widePolicy, trial), WIDE, alt);
            }
        }
    }
    return best <= limit ? best : PANCAKE_MISS;
}
} // namespace pancake

extern "C" int pancake_cap(int n) {
    if (n < 0 || n > pancake::maxSize)
        return PANCAKE_RANGE;
    return pancake::scale::cap(n);
}

extern "C" int pancake_check(const int *input, int n, const int *word, int count) {
    if (n < 0 || n > pancake::maxSize || count < 0 || (n && !input) || (count && !word))
        return 0;
    try {
        return pancake::replay(input, n, word, count);
    } catch (...) {
        return 0;
    }
}

extern "C" int pancake_solve(const int *input, int n, int mode, int *out, int capacity,
                             int *source) {
    const int limit = pancake_cap(n);
    if (limit < 0 || capacity < limit)
        return PANCAKE_RANGE;
    if ((n && !input) || (limit && !out) || mode < PANCAKE_SPRINT || mode > PANCAKE_SHORT)
        return PANCAKE_INVALID;
    try {
        int m = pancake::checkedPrefix(input, n);
        if (m < 0)
            return PANCAKE_INVALID;
        if (!m) {
            if (source)
                *source = ALREADY_SORTED;
            return 0;
        }
        int how = 0, count;
        if (n < 256)
            count = pancake::candidates<uint8_t>(input, n, m, mode, out, limit, how);
        else if (n < 65536)
            count = pancake::candidates<uint16_t>(input, n, m, mode, out, limit, how);
        else
            count = pancake::candidates<uint32_t>(input, n, m, mode, out, limit, how);
        if (count < 0)
            return PANCAKE_MISS;
        if (count > limit || !pancake::quick::verify(input, n, out, count))
            return PANCAKE_INTERNAL;
        if (source)
            *source = how;
        return count;
    } catch (const std::bad_alloc &) {
        return PANCAKE_RANGE;
    } catch (...) {
        return PANCAKE_INTERNAL;
    }
}

template <bool array>
static int checkedQuick(const int *input, int n, int *out, int capacity, int *source) {
    if (n < 0 || n > pancake::scale::scaleLimit)
        return PANCAKE_RANGE;
    const int limit = pancake::scale::cap(n);
    if (capacity < limit)
        return PANCAKE_RANGE;
    if ((n && !input) || (limit && !out))
        return PANCAKE_INVALID;
    try {
        int m = pancake::checkedPrefix(input, n);
        if (m < 0)
            return PANCAKE_INVALID;
        if (!m) {
            if (source)
                *source = ALREADY_SORTED;
            return 0;
        }
        int how = ALREADY_SORTED;
        int count = pancake::quick::propose(input, n, out, limit, how, m, array);
        if (count < 0)
            return PANCAKE_MISS;
        if (count > limit || !pancake::quick::verify(input, n, out, count))
            return PANCAKE_INTERNAL;
        if (source)
            *source = how;
        return count;
    } catch (const std::bad_alloc &) {
        return PANCAKE_RANGE;
    } catch (...) {
        return PANCAKE_INTERNAL;
    }
}

extern "C" int pancake_quick(const int *input, int n, int *out, int capacity, int *source) {
    return checkedQuick<false>(input, n, out, capacity, source);
}
extern "C" int pancake_array(const int *input, int n, int *out, int capacity, int *source) {
    return checkedQuick<true>(input, n, out, capacity, source);
}
