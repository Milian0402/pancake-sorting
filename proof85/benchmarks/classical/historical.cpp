#include "methods.hpp"
#include "classics.hpp"
#include "quick_packed.hpp"
#include "quick_index.hpp"
#include "quick_layers.hpp"

namespace {
template <class S, bool c, bool direct> int on_array(const int *x, int n, int *w) {
    historical::Quick<S, false> s(x, n);
    return historical::solve<c, false, true, direct>(s, w);
}
template <bool c, bool direct> int historical_word(const int *x, int n, int *w) {
    using namespace historical;
    if constexpr (direct)
        n = pancake::quick::activePrefix(x, n);
    if (n < 2)
        return 0;
    if (n <= 32)
        return on_array<pancake::quick::ByteInverse<32>, c, direct>(x, n, w);
    if (n <= 64)
        return on_array<pancake::quick::ByteInverse<64>, c, direct>(x, n, w);
    if (n <= 128)
        return on_array<pancake::quick::ByteInverse<128>, c, direct>(x, n, w);
    if (n <= 255)
        return on_array<pancake::quick::ByteInverse<256>, c, direct>(x, n, w);
    if (n <= 256)
        return on_array<pancake::quick::WordInv<256>, c, direct>(x, n, w);
    if (n <= pancake::quick::denseLimit) {
        historical::Quick<pancake::quick::WordArray, false, true> s(x, n);
        return solve<c, false, true, direct>(s, w);
    }
    if (n >= 131072) {
        historical::Quick<pancake::quick::Layers, true> s(x, n);
        return solve<c, false, true, direct>(s, w);
    }
    historical::Quick<pancake::quick::Pieces, true> s(x, n, int(3 * std::sqrt(n)));
    return solve<c, false, true, direct>(s, w);
}
} // namespace
int compare(Method method, bool checked, const int *x, int n, int *w) {
    int m = checked ? checkedPrefix(x, n) : n;
    if (m < 0)
        return PANCAKE_INVALID;
    if (m == 0)
        return 0;
    int k = method == GP         ? historical_word<false, false>(x, n, w)
            : method == DirectGP ? historical_word<false, true>(x, m, w)
                                 : historical_word<true, false>(x, n, w);
    if (checked && k >= 0 && !replay(x, n, w, k))
        return PANCAKE_INTERNAL;
    return k;
}
int auditG(const int *x, int n, int *w, bool direct) {
    if (direct) {
        while (n && x[n - 1] == n - 1)
            --n;
        if (n < 2)
            return 0;
    }
    historical::Audit t;
    auto run = [&](auto &s) {
        return direct ? historical::solve<false, true, false, true>(s, w, &t)
                      : historical::solve<false, true>(s, w, &t);
    };
    if (n <= 1536) {
        historical::Flat<> a(x, n);
        return run(a);
    }
    historical::Tree a(x, n);
    return run(a);
}
Coverage auditC(const int *x, int n, int *w) {
    historical::Audit t;
    int k;
    if (n <= 1536) {
        historical::Flat<> a(x, n);
        k = historical::solve<true, true>(a, w, &t);
    } else {
        historical::Tree a(x, n);
        k = historical::solve<true, true>(a, w, &t);
    }
    return {t.via[5], t.via[4], t.via[0], t.via[1], t.via[2], t.via[3], t.via[6], k};
}
