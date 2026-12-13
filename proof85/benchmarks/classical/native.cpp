// Expose the same proposal functions to separate the search from replay.
// These translation units are normally linked by solver/build.sh.
#include "pancakes.cpp"
#include "scale.cpp"
#include "methods.hpp"

int checkedPrefix(const int *x, int n) {
    return pancake::checkedPrefix(x, n);
}
bool replay(const int *x, int n, const int *w, int k) {
    return pancake::quick::verify(x, n, w, k);
}
static int proposal(const pancake_book *book, int mode, const int *x, int n, int *out,
                    int *source) {
    int bound = pancake::scale::cap(n);
    if (n <= 4096) {
        int m = pancake::quick::activePrefix(x, n);
        if (!m) {
            *source = ALREADY_SORTED;
            return 0;
        }
        int k = n < 256 ? pancake::candidates<uint8_t>(x, n, m, mode, out, bound, *source)
                        : pancake::candidates<uint16_t>(x, n, m, mode, out, bound, *source);
        if (k != PANCAKE_MISS)
            return k;
    }
    *source = 100;
    pancake::scale::Counters steps;
    auto word = pancake::scale::propose(book->data, x, n,
                                        mode == 0   ? 0
                                        : mode == 1 ? 8
                                                    : 32,
                                        steps);
    std::copy(word.begin(), word.end(), out);
    return int(word.size());
}
int existing(const pancake_book *book, Method method, bool checked, const int *x, int n, int *out,
             int *source) {
    // The checked API computes the theorem cap itself. Give it the actual
    // caller capacity, just as in the direct historical adapters.
    int capacity = 2 * n + 32;
    if (method == Quick || method == ArrayPolicy) {
        auto call = method == Quick ? pancake_quick : pancake_array;
        int result = checked ? call(x, n, out, capacity, source)
                             : pancake::quick::propose(x, n, out, pancake::scale::cap(n), *source,
                                                       -1, method == ArrayPolicy);
        if (result != PANCAKE_MISS)
            return result;
        result = existing(book, Sprint, checked, x, n, out, source);
        *source += 200;
        return result;
    }
    int mode = method == Sprint ? 0 : method == Balanced ? 1 : 2;
    if (!checked)
        return proposal(book, mode, x, n, out, source);
    if (n <= 4096) {
        int result = pancake_solve(x, n, mode, out, capacity, source);
        if (result != PANCAKE_MISS)
            return result;
    }
    *source = 100;
    return pancake_scale(book, x, n, mode == 0 ? 0 : mode == 1 ? 8 : 32, out, capacity, nullptr);
}
