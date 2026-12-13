// Optional Python timing adapters, compiled as a standalone shared library.
// Use the same input validation, replay and buffer size for all three methods.
#include "native.cpp"
#include "historical.cpp"

extern "C" int measure_sort(int method, const int *x, int n, int *out, int capacity) {
    if (n < 2 || n > pancake::scale::scaleLimit || !x || !out || capacity < 2 * n + 32)
        return PANCAKE_RANGE;
    try {
        if (method == Quick)
            return pancake_quick(x, n, out, capacity, nullptr);
        if (method == GP || method == Chitturi)
            return compare(Method(method), true, x, n, out);
        return PANCAKE_INVALID;
    } catch (...) {
        return PANCAKE_INTERNAL;
    }
}
