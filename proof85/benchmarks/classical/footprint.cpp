// Optional cold-call and process high-water check. Launch a fresh process
// for every sample. Measure before the independent replay allocates its tree.
#include "families.hpp"
#include "methods.hpp"
#include "limits.hpp"
#include <sys/resource.h>
#include <chrono>
#include <cstdio>
#include <memory>
#include <stdexcept>

using Clock = std::chrono::steady_clock;
static long long peak() {
    struct rusage u{};
    if (getrusage(RUSAGE_SELF, &u) != 0)
        throw std::runtime_error("getrusage failed");
#ifdef __APPLE__
    return u.ru_maxrss;
#else
    return 1024LL * u.ru_maxrss; // Linux
#endif
}
int main(int argc, char **argv) {
    if (argc != 5)
        return 2;
    const int n = std::stoi(argv[2]), id = std::stoi(argv[3]), sample = std::stoi(argv[4]);
    if (n < 2 || n > pancake::scale::scaleLimit || id < 0 || id >= MethodCount || sample < 0)
        return 2;
    Method method = Method(id);
    gen::Generator rng(0x71a1b935ULL + uint64_t(n) * 65537 + sample);
    auto p = rng.make("uniform", n);
    std::vector<int> out(2 * n + 32);
    int src = 0, len = -1;
    auto before = peak();
    std::unique_ptr<pancake_book, decltype(&pancake_close)> book(nullptr, pancake_close);
    std::unique_ptr<void, decltype(&close_prior)> old(nullptr, close_prior);
    auto start = Clock::now();
    if (method < Quick) {
        len = compare(method, true, p.data(), n, out.data());
    } else if (method >= PriorSprint && method <= PriorShort) {
        old.reset(open_prior(argv[1]));
        if (!old)
            return 3;
        len = prior(old.get(), method - PriorSprint, true, p.data(), n, out.data(), &src);
    } else {
        const bool fast = method == Quick || method == ArrayPolicy;
        auto call = method == ArrayPolicy ? pancake_array : pancake_quick;
        if (fast)
            len = call(p.data(), n, out.data(), int(out.size()), &src);
        if (!fast || len == PANCAKE_MISS) {
            book.reset(pancake_open(argv[1]));
            if (!book)
                return 3;
            len = existing(book.get(), fast ? Sprint : method, true, p.data(), n, out.data(), &src);
            if (fast)
                src += 200;
        }
    }
    auto elapsed =
        std::chrono::duration_cast<std::chrono::nanoseconds>(Clock::now() - start).count();
    auto high = peak();
    if (len < 0 || len > int(out.size()) || (method >= Quick && len > pancake::scale::cap(n)) ||
        !pancake_scale_check(p.data(), n, out.data(), len))
        return 4;
    std::printf("%d,%d,%s,%lld,%lld,%lld,%d,%d\n", n, sample, names[method], before, high,
                (long long)elapsed, len, src);
}
