#pragma once
#include <algorithm>
#include <vector>
#include <memory>
#include <cmath>
#include "quick_packed.hpp"
#include "quick_compose.hpp"
namespace pancake::quick {
// Intervals on a bottom-to-top coordinate u. The physical array is top-to-bottom.
// Decode an offset x using fold(x)=x (x >= 0), fold(x)=~x (x < 0).
// The label at u is base[fold(u+shift[j])] for edge[j] <= u < edge[j+1].
// The initial shift is -n. A turn reflects u around (2*n-k-1)/2.
class Batch {
    int bound, count;
    std::unique_ptr<int[]> mem;
    int *p, *tmp, *edge, *shift;
    int block(int q) const { return int(std::upper_bound(edge, edge + count, q) - edge) - 1; }
    void rebuild() {
        for (int i = 0; i < count; ++i) {
            int a = edge[i], b = edge[i + 1], offset = shift[i] + a;
            if (offset < 0) {
                std::copy_n(p + ~(offset + b - a - 1), b - a, tmp + (n - b));
            } else {
                std::reverse_copy(p + offset, p + offset + b - a, tmp + (n - b));
            }
        }
        std::swap(p, tmp);
        count = 1;
        edge[1] = n;
        shift[0] = -n;
    }
    static void invert(int *a, int len, int z) {
        for (int j = 0; j < len / 2; ++j) {
            int l = a[j], r = a[len - 1 - j];
            a[j] = z - r;
            a[len - 1 - j] = z - l;
        }
        if (len & 1)
            a[len / 2] = z - a[len / 2];
    }

  public:
    int n;
    Batch(const int *x, int size, int limit = 0)
        : bound(limit ? limit : std::max(32, int(std::sqrt(size)))), count(1),
          mem(new int[2 * size + 2 * bound + 2]), p(mem.get()), tmp(p + size), edge(tmp + size),
          shift(edge + bound + 1), n(size) {
        std::copy_n(x, n, p);
        edge[0] = 0;
        edge[1] = n;
        shift[0] = -n;
    }
    void flip(int k) {
        if (k < 2)
            return;
        if (count == bound)
            rebuild();
        int q = n - k;
        int j = block(q);
        if (edge[j] != q) {
            int head = shift[j++];
            invert(edge + j, count - j + 1, n + q);
            invert(shift + j, count - j, -n - q);
            shift[count++] = -n - q - head;
            edge[count] = n;
        } else {
            invert(edge + j + 1, count - j - 1, n + q);
            invert(shift + j, count - j, -n - q);
        }
    }
    bool sorted() {
        for (int j = 0; j < count; ++j) {
            int a = edge[j], b = edge[j + 1], x = a + shift[j];
            if (x < 0) {
                for (int i = 0; i < b - a; ++i)
                    if (p[(~x) - i] != n - 1 - a - i)
                        return false;
            } else {
                for (int i = 0; i < b - a; ++i)
                    if (p[x + i] != n - 1 - a - i)
                        return false;
            }
        }
        return true;
    }
};
// Independent of the proposal. This path accepts only permutations that
// passed the public input check. Never truncate an unchecked input to 16 bits.
inline bool verify(const int *x, int n, const int *word, int count) {
    if (!count) {
        for (int i = 0; i < n; ++i)
            if (x[i] != i)
                return false;
        return true;
    }
    if (n < 2 || count < 0)
        return false;
    int m = 0;
    for (int i = 0; i < count; ++i) {
        int k = word[i];
        if (k < 2 || k > n)
            return false;
        m = std::max(m, k);
    }
    unsigned diff = 0;
    for (int i = m; i < n; ++i)
        diff |= unsigned(x[i]) ^ unsigned(i);
    if (diff)
        return false;
#if defined(__aarch64__) && !defined(PANCAKE_PORTABLE)
    // Prefix reversals are involutions. Start from the desired order, run
    // the cuts backwards on byte-sized ranks and compare the result with
    // the caller's full-width labels. The checks above bound each table
    // index and already account for the untouched suffix.
    if (m <= 32) {
        alignas(16) uint8_t expected[32];
        if (m <= 16) {
            auto a = vld1q_u8(permutations.idx[0]);
            for (int j = count; j-- > 0;)
                a = vqtbl1q_u8(a, vld1q_u8(permutations.idx[word[j]]));
            vst1q_u8(expected, a);
        } else {
            auto a = vld1q_u8_x2(permutations.idx[0]);
            for (int j = count; j-- > 0;) {
                const auto *mask = permutations.idx[word[j]];
                uint8x16_t lo = vqtbl2q_u8(a, vld1q_u8(mask));
                a.val[1] = vqtbl2q_u8(a, vld1q_u8(mask + 16));
                a.val[0] = lo;
            }
            vst1q_u8_x2(expected, a);
        }
        for (int i = 0; i < m; ++i)
            diff |= unsigned(x[i]) ^ expected[i];
        return diff == 0;
    }
#endif
    if (m <= 1536) {
        uint16_t p[1536];
        for (int i = 0; i < m; ++i)
            p[i] = uint16_t(x[i]);
        for (int i = 0; i < count; ++i)
            reverse(p, word[i]);
        for (int i = 0; i < m; ++i)
            if (p[i] != i)
                return false;
        return true;
    }
    if (m >= 524288 && count > 256)
        return Composer{}.replay(x, m, word, count);
    Batch b(x, m);
    for (int i = 0; i < count; ++i)
        b.flip(word[i]);
    return b.sorted();
}
} // namespace pancake::quick
