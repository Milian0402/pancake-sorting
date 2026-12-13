#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <memory>
#include <cstdlib>
#if defined(__aarch64__) && !defined(PANCAKE_PORTABLE)
#include <arm_neon.h>
#endif
namespace pancake::quick {
// Trim a fixed suffix without a branch on every element. The last label
// alone excludes the common unsorted case. Check every slot before
// discarding a group, including on input that has not been validated yet.
inline int activePrefix(const int *x, int n) {
    if (!n || x[n - 1] != n - 1)
        return n;
    while (n >= 32) {
        unsigned diff = 0;
        for (int j = n - 32; j < n; ++j)
            diff |= unsigned(x[j]) ^ unsigned(j);
        if (diff)
            break;
        n -= 32;
    }
    if (n >= 8 && n < 32 && !x[0]) {
        static constexpr auto identity = [] {
            std::array<int, 32> a{};
            for (int i = 0; i < 32; ++i)
                a[i] = i;
            return a;
        }();
        if (std::equal(x, x + n, identity.begin()))
            return 0;
    }
    while (n && x[n - 1] == n - 1)
        --n;
    return n;
}
#if defined(__aarch64__) && !defined(PANCAKE_PORTABLE)
inline uint16x8_t reverse8(uint16x8_t x) {
    auto r = vrev64q_u16(x);
    return vextq_u16(r, r, 4);
}
inline void exchange16(uint16_t *x, uint16_t *y) {
    // All reads precede all writes. The two ranges may overlap at the middle.
    auto a = vld1q_u16(x), b = vld1q_u16(x + 8), c = vld1q_u16(y), d = vld1q_u16(y + 8);
    vst1q_u16(x, reverse8(d));
    vst1q_u16(x + 8, reverse8(c));
    vst1q_u16(y, reverse8(b));
    vst1q_u16(y + 8, reverse8(a));
}
#endif
inline void reverse(uint16_t *p, int k) {
#if defined(__aarch64__) && !defined(PANCAKE_PORTABLE)
    while (k >= 48) {
        exchange16(p, p + k - 16);
        p += 16;
        k -= 32;
    }
    if (k >= 32) {
        auto a = vld1q_u16(p), b = vld1q_u16(p + k - 8);
        vst1q_u16(p, reverse8(b));
        vst1q_u16(p + k - 8, reverse8(a));
        k -= 16;
        p += 8;
    }
    if (k >= 16) {
        exchange16(p, p + k - 16);
        return;
    }
    if (k >= 8) {
        auto a = vld1q_u16(p), b = vld1q_u16(p + k - 8);
        vst1q_u16(p, reverse8(b));
        vst1q_u16(p + k - 8, reverse8(a));
        return;
    }
#endif
    std::reverse(p, p + k);
}

inline int lookup(const uint16_t *p, int n, int x) {
#if defined(__aarch64__) && !defined(PANCAKE_PORTABLE)
    auto z = vdupq_n_u16(uint16_t(x));
    int j = 0;
    for (; j + 32 <= n; j += 32) {
        auto a = vceqq_u16(vld1q_u16(p + j), z), b = vceqq_u16(vld1q_u16(p + j + 8), z);
        auto c = vceqq_u16(vld1q_u16(p + j + 16), z), d = vceqq_u16(vld1q_u16(p + j + 24), z);
        auto lo = vorrq_u16(a, b), hi = vorrq_u16(c, d);
        if (vmaxvq_u16(vorrq_u16(lo, hi))) {
            int lane = __builtin_ctzll(
                           vget_lane_u64(vreinterpret_u64_u8(vmovn_u16(vorrq_u16(lo, hi))), 0)) >>
                       3;
            return j + 16 * (vmaxvq_u16(hi) != 0) + 8 * (vmaxvq_u16(vorrq_u16(b, d)) != 0) + lane;
        }
    }
    return int(std::find(p + j, p + n, uint16_t(x)) - p);
#else
    return int(std::find(p, p + n, uint16_t(x)) - p);
#endif
}
// Compact storage for two through 255 labels. The plate fits in one byte.
// These masks reverse the requested part and leave the other bytes in place.
#if defined(__aarch64__) && !defined(PANCAKE_PORTABLE)
struct Masks {
    uint8_t idx[33][32]{};
    constexpr Masks() {
        for (int k = 0; k <= 32; ++k)
            for (int j = 0; j < 32; ++j)
                idx[k][j] = uint8_t(j < k ? k - 1 - j : j);
    }
};
inline constexpr Masks permutations{};
inline uint8x16_t rev16(uint8x16_t y) {
    y = vrev64q_u8(y);
    return vextq_u8(y, y, 8);
}
inline uint64_t laneMask(uint8x16_t hit) {
    return vget_lane_u64(vreinterpret_u64_u8(vshrn_n_u16(vreinterpretq_u16_u8(hit), 4)), 0);
}
#endif
struct ByteArray {
    alignas(16) uint8_t p[256];
    int n;
    ByteArray(const int *x, int size) : n(size) {
        for (int i = 0; i < n; ++i)
            p[i] = uint8_t(x[i]);
        std::fill(p + n, p + ((n | 31) + 1), uint8_t(n));
    }
    int label(int i) const { return p[i]; }
    int pos(int x) const {
#if defined(__aarch64__) && !defined(PANCAKE_PORTABLE)
        uint8x16_t y = vdupq_n_u8(uint8_t(x));
        for (int i = 0; i <= n; i += 32) {
            uint8x16_t a = vceqq_u8(vld1q_u8(p + i), y);
            uint8x16_t b = vceqq_u8(vld1q_u8(p + i + 16), y);
            if (vmaxvq_u8(vorrq_u8(a, b))) {
                auto l = laneMask(a), h = laneMask(b);
                return i + (l ? __builtin_ctzll(l) >> 2 : 16 + (__builtin_ctzll(h) >> 2));
            }
        }
        return n + 1;
#else
        return int(std::find(p, p + n + 1, uint8_t(x)) - p);
#endif
    }
    void flip(int k) {
#if defined(__aarch64__) && !defined(PANCAKE_PORTABLE)
        auto a = p;
        while (k > 32) {
            auto left = vld1q_u8(a), right = vld1q_u8(a + k - 16);
            vst1q_u8(a, rev16(right));
            vst1q_u8(a + k - 16, rev16(left));
            a += 16;
            k -= 32;
        }
        const auto m = permutations.idx[k];
        if (k <= 16) {
            vst1q_u8(a, vqtbl1q_u8(vld1q_u8(a), vld1q_u8(m)));
        } else {
            auto pair = vld1q_u8_x2(a);
            vst1q_u8(a, vqtbl2q_u8(pair, vld1q_u8(m)));
            vst1q_u8(a + 16, vqtbl2q_u8(pair, vld1q_u8(m + 16)));
        }
#else
        std::reverse(p, p + k);
#endif
    }
};
inline constexpr int denseLimit = 2304;
struct WordArray {
    uint16_t p[denseLimit + 32];
    int n;
    WordArray(const int *x, int size) : n(size) {
        for (int i = 0; i < n; ++i)
            p[i] = uint16_t(x[i]);
        std::fill_n(p + n, 32, UINT16_MAX);
        p[n] = uint16_t(n);
    }
    int pos(int x) const { return lookup(p, (n | 31) + 1, x); }
    void flip(int k) { reverse(p, k); }
    int label(int i) const { return p[i]; }
};
// Position lookup takes constant time in the inverse view. Ranks below
// k change to k-1-rank in parallel. The two out-of-range neighbors of
// the label line are sentinels. The fixed plate remains at position n.
template <class Array, class T, int N> struct Inverse : Array {
    static constexpr int extent = N + 16 / sizeof(T);
    alignas(16) T loc[extent];
    Inverse(const int *x, int n) : Array(x, n) {
        std::fill_n(loc, extent, T(-1));
        for (int i = 0; i < n; ++i)
            loc[x[i] + 2] = T(i);
        loc[n + 2] = T(n);
    }
    int pos(int x) const { return loc[x + 2]; }
    void flip(int k) {
#if defined(__aarch64__) && !defined(PANCAKE_PORTABLE)
        if constexpr (N == 32 && sizeof(T) == 1) {
            const auto *mask = permutations.idx[k];
            auto pair = vld1q_u8_x2(this->p);
            vst1q_u8(this->p, vqtbl2q_u8(pair, vld1q_u8(mask)));
            vst1q_u8(this->p + 16, vqtbl2q_u8(pair, vld1q_u8(mask + 16)));
        } else
#endif
            Array::flip(k);
        for (T &pos : loc)
            pos = pos < k ? T(k - 1 - pos) : pos;
    }
};
template <int N> using ByteInverse = Inverse<ByteArray, uint8_t, N>;
template <int N> using WordInv = Inverse<WordArray, uint16_t, N>;

} // namespace pancake::quick
