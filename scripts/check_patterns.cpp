// Check the claimed distances in data/patterns.csv. C++17, no dependencies.
// The plate is label n. A gap separates labels that differ by more than one.
// A flip can only change the status of the edge immediately below the cut.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Stack = std::array<std::uint8_t, 41>;

bool adjacent(int a, int b) { return std::abs(a - b) == 1; }

struct Search {
    struct Entry {
        Stack stack{};
        int slack = -1;
    };

    const int n;
    std::uint64_t nodes = 0;
    std::vector<Entry> cache;

    explicit Search(int size) : n(size), cache(1u << 20) {}

    Entry& slot(const Stack& p) {
        // These bytes only select a cache slot. A hit requires full equality.
        std::uint64_t h = 0;
        for (int i = 0; i + 8 <= n; i += 8) {
            std::uint64_t chunk;
            std::memcpy(&chunk, p.data() + i, 8);
            h = (h ^ chunk) * 0x9e3779b97f4a7c15ULL;
        }
        return cache[h >> 44];
    }

    // Is sorting possible in at most gaps + slack further flips?
    bool possible(Stack& p, int gaps, int slack) {
        if (slack < 0) return false;
        if (gaps == 0) return true;
        ++nodes;
        Entry* entry = nullptr;
        if (slack > 0) {
            entry = &slot(p);
            if (entry->slack >= slack && entry->stack == p) return false;
        }
        for (int k = 2; k <= n; ++k) {
            const bool after = adjacent(p[0], p[k]);
            if (slack == 0 && !after) continue;
            const int change = int(adjacent(p[k - 1], p[k])) - int(after);
            const int next = slack - 1 - change;
            if (next < 0) continue;
            std::reverse(p.begin(), p.begin() + k);
            if (possible(p, gaps + change, next)) return true;
            std::reverse(p.begin(), p.begin() + k);
        }
        // Only a completed exclusion may be reused. At the same stack,
        // failure for this budget implies failure for every smaller budget.
        if (entry) *entry = {p, slack};
        return false;
    }
};

void require(bool condition, const char* message) {
    if (!condition) throw std::runtime_error(message);
}

std::vector<int> numbers(const std::string& field) {
    std::istringstream input(field);
    std::vector<int> v;
    for (int x; input >> x;) v.push_back(x);
    require(input.eof(), "Invalid list of integers");
    return v;
}

int main(int argc, char** argv) try {
    require(argc == 1 || (argc == 2 && std::string(argv[1]) == "--small"),
            "Usage: check_patterns [--small] < data/patterns.csv");
    std::string line;
    std::getline(std::cin, line);
    require(line == "family,copies,n,distance,stack,flips", "Unexpected header");
    int rows = 0;
    while (std::getline(std::cin, line)) {
        std::istringstream row(line);
        std::array<std::string, 6> f;
        for (auto& field : f)
            require(bool(std::getline(row, field, ',')), "Missing column");
        require(row.eof(), "Extra column");
        const int n = std::stoi(f[2]), distance = std::stoi(f[3]);
        auto labels = numbers(f[4]), word = numbers(f[5]);
        require(n >= 1 && n <= 40 && int(labels.size()) == n, "Invalid size");
        require(int(word.size()) == distance && distance <= 2 * n, "Invalid length");
        Stack p{};
        for (int i = 0; i < n; ++i) {
            require(0 <= labels[i] && labels[i] < n, "Label outside range");
            p[i] = static_cast<std::uint8_t>(labels[i]);
        }
        p[n] = static_cast<std::uint8_t>(n);
        auto q = p;
        for (int k : word) {
            require(2 <= k && k <= n, "Illegal flip");
            std::reverse(q.begin(), q.begin() + k);
        }
        for (int i = 0; i < n; ++i) require(q[i] == i, "Word does not sort");
        ++rows;
        if (argc == 2 && n > 30) continue;
        int gaps = 0;
        for (int i = 0; i < n; ++i) gaps += !adjacent(p[i], p[i + 1]);
        Search search(n);
        require(!search.possible(p, gaps, distance - 1 - gaps),
                "A shorter word exists");
        std::cout << f[0] << f[1] << "  distance " << distance
                  << "  nodes " << search.nodes << std::endl;
    }
    require(rows == 13, "Expected 13 instances");
    return 0;
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
