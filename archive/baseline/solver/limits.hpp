#pragma once
#include <algorithm>
namespace pancake::scale {
constexpr int A = 8, B = 10, C = 5;
constexpr int bodyAddress = 8029869;
constexpr int debutPaths = 3616, gainPaths = 854, localTurns = 9;
// One slot per possible inverse prediction, plus the origin itself.
constexpr int exposure = 360;
inline int rounds(int n) { return std::max(0, n - 2 * exposure - 4) / (6 * (exposure + 1)); }
constexpr int scaleLimit = 2000000;
inline int cap(int n) {
    if (n <= 2)
        return std::max(0, n - 1);
    if (n <= 5)
        return n;
    if (n == 11)
        return 13;
    return std::min((A * n - 4 - rounds(n)) / C, std::max(n + 1, 2 * n - 10));
}
inline int reserve(int w) {
    int plateau = w >= 46 ? 50 : w >= 40 ? 45 : w >= 36 ? 40 : w >= 28 ? 35 : w >= 20 ? 25 : 20;
    return std::max(plateau, w + 2) / C;
}
} // namespace pancake::scale
