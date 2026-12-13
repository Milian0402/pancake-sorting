// Compiled leaf-replacement searcher for the champion calculus.
//
// Ports src/pilot_leaf_search.py exactly: states are the certificate's
// symbolic strings (space-separated objects; `_` anonymous sublists, letters,
// `~`-bonded blocks), moves are prefix flips at object boundaries (each
// object character-reversed) followed by greedy adjacent-label contractions
// (the certificate's three forms), and the question per case is IDDFS: does a
// sequence of at most D flips achieve 13*(-dS) + 18*(-dB) >= 8*flips?
// Branch-and-bound prune: remaining flips cannot close the gap. The Python
// pilot is the reference implementation; found sequences are replayed
// independently through the certificate verifier before they count.
//
// Build: c++ -std=c++20 -O3 -DNDEBUG -march=native src/leaf_search.cpp -o leaf_search
// Usage: ./leaf_search cases.tsv depthCap stateCapMB

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>

namespace {

constexpr long SINGLETON = 13, BLOCK = 18, FLIP = 8;
constexpr long MAX_DROP = std::max({2 * SINGLETON - BLOCK, SINGLETON, BLOCK});

using State = std::vector<std::string>;

bool isGap(const std::string& o) { return o == "_"; }

std::string reverseObject(const std::string& o) {
    if (isGap(o)) return o;
    return std::string(o.rbegin(), o.rend());
}

State flipAt(const State& s, size_t cut) {
    State out;
    out.reserve(s.size());
    for (size_t i = cut; i-- > 0;) out.push_back(reverseObject(s[i]));
    for (size_t i = cut; i < s.size(); ++i) out.push_back(s[i]);
    return out;
}

bool isLetter(char c) { return c >= 'A' && c <= 'Z'; }

char rightLabel(const std::string& o) {
    return !o.empty() && isLetter(o.back()) ? o.back() : '\0';
}
char leftLabel(const std::string& o) {
    return !o.empty() && isLetter(o.front()) ? o.front() : '\0';
}

bool adjacentLabels(char a, char b) {
    int d = a - b;
    return d == 1 || d == -1;
}

bool isSingletonObj(const std::string& o) {
    return o.size() == 1 && isLetter(o[0]);
}

// Greedy contraction; accumulates intrinsic dS, dB.
void contract(State& s, long& ds, long& db) {
    bool changed = true;
    while (changed) {
        changed = false;
        for (size_t i = 0; i + 1 < s.size(); ++i) {
            const std::string &a = s[i], &b = s[i + 1];
            if (isGap(a) || isGap(b)) continue;
            char ra = rightLabel(a), lb = leftLabel(b);
            if (!ra || !lb || !adjacentLabels(ra, lb)) continue;
            bool sa = isSingletonObj(a), sb = isSingletonObj(b);
            if (sa && sb) { ds -= 2; db += 1; }
            else if (sa || sb) { ds -= 1; }
            else { db -= 1; }
            std::string merged = a + "~" + b;
            s[i] = std::move(merged);
            s.erase(s.begin() + i + 1);
            changed = true;
            break;
        }
    }
}

std::string serialize(const State& s) {
    std::string out;
    for (auto& o : s) { out += o; out += ' '; }
    return out;
}

struct Searcher {
    enum class Status { Cracked, Holds, ResourceLimit };

    struct Result {
        Status status;
        long depth;
    };

    long depthCap;
    size_t byteCap, bytesUsed = 0;
    std::unordered_map<std::string, long> bestDepth;
    std::vector<int> path;
    bool resourceLimited = false;

    Searcher(long depthCapIn, size_t byteCapIn)
        : depthCap(depthCapIn), byteCap(byteCapIn) {}

    bool reserveState(const std::string& key) {
        const size_t cost = key.size() + 64;
        if (cost > byteCap || bytesUsed > byteCap - cost) {
            resourceLimited = true;
            return false;
        }
        bytesUsed += cost;
        return true;
    }

    bool dfs(const State& s, long ds, long db, long flips, long budget) {
        if (resourceLimited) return false;
        long drop = SINGLETON * (-ds) + BLOCK * (-db);
        if (flips > 0 && drop >= FLIP * flips) return true;
        long remaining = budget - flips;
        if (remaining <= 0) return false;
        if (drop + remaining * MAX_DROP < FLIP * (flips + 1)) return false;
        for (size_t cut = 1; cut <= s.size(); ++cut) {
            State next = flipAt(s, cut);
            long dds = 0, ddb = 0;
            contract(next, dds, ddb);
            std::string key = serialize(next);
            const long nextDepth = flips + 1;
            auto prior = bestDepth.find(key);
            if (prior != bestDepth.end() && prior->second <= nextDepth) continue;
            if (prior == bestDepth.end()) {
                if (!reserveState(key)) return false;
                bestDepth.emplace(std::move(key), nextDepth);
            } else {
                // A shallower path has more remaining flips and dominates the
                // earlier visit. Reopen it instead of treating `seen` as a
                // path-independent proof that the state is exhausted.
                prior->second = nextDepth;
            }
            path.push_back(int(cut));
            if (dfs(next, ds + dds, db + ddb, flips + 1, budget)) return true;
            path.pop_back();
        }
        return false;
    }

    Result solve(const State& start) {
        for (long budget = 1; budget <= depthCap; ++budget) {
            bestDepth.clear();
            bytesUsed = 0;
            path.clear();
            resourceLimited = false;
            std::string startKey = serialize(start);
            if (!reserveState(startKey)) return {Status::ResourceLimit, budget};
            bestDepth.emplace(std::move(startKey), 0);
            if (dfs(start, 0, 0, 0, budget)) return {Status::Cracked, budget};
            if (resourceLimited) return {Status::ResourceLimit, budget};
        }
        return {Status::Holds, depthCap};
    }
};

}  // namespace

int main(int argc, char** argv) {
    if (argc < 4) {
        std::fprintf(stderr, "usage: leaf_search cases.tsv depthCap stateCapMB\n");
        return 2;
    }
    std::ifstream in(argv[1]);
    long depthCap = std::atol(argv[2]);
    size_t byteCap = size_t(std::atol(argv[3])) << 20;
    std::string line;
    while (std::getline(in, line)) {
        auto tab = line.find('\t');
        if (tab == std::string::npos) continue;
        std::string name = line.substr(0, tab);
        std::string stateText = line.substr(tab + 1);
        for (auto& c : stateText) if (c == '|') c = ' ';
        State start;
        std::stringstream ss(stateText);
        std::string obj;
        while (ss >> obj) start.push_back(obj);
        Searcher searcher(depthCap, byteCap);
        Searcher::Result result = searcher.solve(start);
        if (result.status == Searcher::Status::Cracked) {
            std::string cuts;
            for (int c : searcher.path) cuts += std::to_string(c) + ",";
            std::printf("%s\tcracked\t%ld\t%s\n", name.c_str(), result.depth,
                        cuts.c_str());
        } else if (result.status == Searcher::Status::ResourceLimit) {
            std::printf("%s\tresource_limit\t%ld\t-\n", name.c_str(),
                        result.depth);
        } else {
            std::printf("%s\tholds\t%ld\t-\n", name.c_str(), depthCap);
        }
        std::fflush(stdout);
    }
    return 0;
}
