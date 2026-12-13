#include "pattern.hpp"
#include <cstdio>
#include <cstring>
#include <stdexcept>
#include <vector>
using namespace pancake;

// Build the prefix-length field of a breadth-first tree. The signed
// search starts at the sorted word for every subset of singleton labels.
// This generates all 3^n n! words because flips preserve each label type.
template <bool Signed> void make(int n, bool lean = false) {
    const auto size = sizeOfTable(n, Signed);
    std::vector<unsigned char> back(size, 15);
    std::vector<Pattern> frontier;
    frontier.reserve(size);
    for (int t = 0; t < (Signed ? 1 << n : 1); ++t) {
        Pattern p;
        for (int j = 0; j < n; ++j)
            p.digits[j] = Signed ? 3 * j + ((t >> j) & 1) : j;
        back[p.index<Signed>(n)] = 0;
        frontier.push_back(p);
    }
    for (int i = 0; i < int(frontier.size()); ++i) {
        for (int k = Signed ? 1 : 2; k <= n; ++k) {
            auto p = frontier[i];
            p.turn<Signed>(k);
            int hash = p.index<Signed>(n);
            if (back[hash] == 15) {
                back[hash] = k;
                frontier.push_back(p);
            }
        }
    }
    if (int(frontier.size()) != size)
        throw std::runtime_error("Incomplete BFS");
    if (lean) {
        for (auto k : back)
            std::putchar('0' + k);
        return;
    }
    std::printf("static const unsigned char %c%d[] = {\n", Signed ? 's' : 'u', n);
    for (int j = 0; j < size; j += 2) {
        unsigned b = back[j] | (j + 1 < size ? unsigned(back[j + 1]) << 4 : 0U);
        std::printf("%d,%s", b, j % 48 == 46 ? "\n" : "");
    }
    std::puts("};");
}
int main(int argc, char **argv) {
    if (argc == 2 && std::strcmp(argv[1], "--lean") == 0) {
        for (int n = 0; n <= 10; ++n)
            make<false>(n, true);
        return std::ferror(stdout) || std::fflush(stdout);
    }
    if (argc != 1)
        return 2;
    std::puts("// Built locally by make_tables.cpp");
    for (int n = 0; n <= 10; ++n)
        make<false>(n);
    for (int n = 0; n <= 6; ++n)
        make<true>(n);
    std::puts("static const unsigned char *const plain[] = {u0,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10};");
    std::puts("static const unsigned char *const intervals[] = {s0,s1,s2,s3,s4,s5,s6};");
    return std::ferror(stdout) || std::fflush(stdout);
}
