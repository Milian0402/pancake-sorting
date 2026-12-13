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
    // With at most nine labels the diameter is ten. Encode a whole
    // shortest word in base nine, with digits k-1 and zero as terminator.
    // 9^10 fits in 32 bits. No change to the small Lean certificate.
    const bool pack = !Signed && n <= 9 && !lean;
    std::vector<uint32_t> words(pack ? size : 0);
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
        const uint64_t tail = pack ? words[frontier[i].index<false>(n)] : 0;
        for (int k = Signed ? 1 : 2; k <= n; ++k) {
            auto p = frontier[i];
            p.turn<Signed>(k);
            int hash = p.index<Signed>(n);
            if (back[hash] == 15) {
                back[hash] = k;
                if (pack) {
                    const uint64_t word = 9 * tail + k - 1;
                    if (word > UINT32_MAX)
                        throw std::runtime_error("Word too long to pack");
                    words[hash] = uint32_t(word);
                }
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
    if (pack) {
        std::puts("#ifdef PANCAKE_QUICK_TABLES");
        std::printf("static const uint32_t q%d[] = {\n", n);
        for (int j = 0; j < size; ++j)
            std::printf("%uU,%s", unsigned(words[j]), j % 10 == 9 ? "\n" : "");
        std::puts("};\n#endif");
    }
    std::printf("static const unsigned char %c%d[] = {\n", Signed ? 's' : 'u', n);
    for (int j = 0; j < size; j += 2) {
        unsigned b = back[j] | (j + 1 < size ? unsigned(back[j + 1]) << 4 : 0U);
        std::printf("%d,%s", b, j % 48 == 46 ? "\n" : "");
    }
    std::puts("};");
}
// Start from the sorted permutation. Keep up to eight short routes for
// each configuration of the largest labels, with distinct actions on
// the other nine. A complete unranking table for 12! is unnecessary.
void makePlacements() {
    struct Entry {
        std::array<unsigned char, 12> labels{};
        uint32_t cuts = 0;
    };
    constexpr int size = 13 * 13 * 13, width = 8;
    std::vector<std::array<uint64_t, width>> routes(size);
    for (int n = 10; n <= 12; ++n) {
        std::vector<Entry> queue;
        auto add = [&](const Entry &a) {
            int pos[12];
            pos[9] = pos[10] = pos[11] = 12;
            for (int j = 0; j < n; ++j)
                pos[a.labels[j]] = j;
            auto &row = routes[pos[9] + 13 * pos[10] + 169 * pos[11]];
            if (row.back())
                return;
            // Seven cut nibbles followed by the nine original positions.
            uint64_t value = a.cuts;
            for (int j = 0; j < 9; ++j)
                value |= uint64_t(pos[j]) << (28 + j * 4);
            for (auto &b : row) {
                if (!b) {
                    b = value;
                    queue.push_back(a);
                    return;
                }
                if ((value >> 28) == (b >> 28))
                    return;
            }
        };
        Entry root;
        for (int i = 0; i < n; ++i)
            root.labels[i] = i;
        add(root);
        for (size_t j = 0; j < queue.size(); ++j) {
            Entry a = queue[j];
            if (a.cuts >> 24)
                break;
            for (int k = n; k >= 2; --k) {
                if (unsigned(k) == (a.cuts & 15))
                    continue;
                Entry b = a;
                for (int i = 0; i < k / 2; ++i)
                    std::swap(b.labels[i], b.labels[k - 1 - i]);
                b.cuts = (a.cuts << 4) | unsigned(k);
                add(b);
            }
        }
        for (const auto &a : queue) {
            auto p = a.labels;
            for (unsigned w = a.cuts; w; w >>= 4)
                std::reverse(p.begin(), p.begin() + (w & 15));
            if (p != root.labels)
                throw std::runtime_error("Bad placement route");
        }
    }
    std::puts("#ifdef PANCAKE_QUICK_TABLES\nstatic const uint64_t placement[][8] = {");
    int reached = 0;
    for (const auto &row : routes) {
        reached += row[0] != 0;
        std::putchar('{');
        for (auto item : row)
            std::printf("%lluULL,", static_cast<unsigned long long>(item));
        std::puts("},");
    }
    if (reached != 10 + 11 * 10 + 12 * 11 * 10)
        throw std::runtime_error("Incomplete placement BFS");
    std::puts("};\n#endif");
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
    makePlacements();
    for (int n = 0; n <= 10; ++n)
        make<false>(n);
    for (int n = 0; n <= 6; ++n)
        make<true>(n);
    std::puts("#ifdef PANCAKE_QUICK_TABLES");
    std::puts("static const uint32_t *const words[] = {q0,q1,q2,q3,q4,q5,q6,q7,q8,q9};");
    std::puts("#endif");
    std::puts("static const unsigned char *const plain[] = {u0,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10};");
    std::puts("static const unsigned char *const intervals[] = {s0,s1,s2,s3,s4,s5,s6};");
    return std::ferror(stdout) || std::fflush(stdout);
}
