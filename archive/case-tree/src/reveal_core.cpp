// Compiled reveal-game core. See reveal_core_spec.md for the contract.
//
// Mirrors, function for function, the semantics of src/reveal_game.py:
// canonical cyclic cases, flip/observe/forget outcome enumeration with the
// junction and reveal disjunctions, and two-phase energy lifting (eager and
// lazy). Nothing here is trusted: Python cross-validates the enumeration and
// independently verifies any certificate this program emits.
//
// Build: c++ -std=c++20 -O3 -DNDEBUG -march=native src/reveal_core.cpp -o reveal_core
// Modes:
//   ./reveal_core xval          line protocol for cross-validation
//   ./reveal_core lazy A B c cap creditFlips exploreBudget batch [seed.tsv [cert.tsv]]
//   ./reveal_core eager A B c cap creditFlips [cert.tsv]

#include <algorithm>
#include <array>
#include <functional>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <deque>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace {

constexpr int MAX_OBJECTS = 32;   // tokens + gaps during construction
constexpr int MAX_IDS = 32;

struct Case {
    // kind: 1 = gap, 2 = singleton, 3 = block
    std::array<uint8_t, MAX_OBJECTS> kind{};
    std::array<uint8_t, MAX_OBJECTS> idA{};  // top-facing endpoint
    std::array<uint8_t, MAX_OBJECTS> idB{};  // bottom-facing endpoint
    uint8_t objects = 0;
    bool cycle = false;
    std::vector<std::pair<uint8_t, uint8_t>> edges;  // sorted, a < b

    bool operator==(const Case& other) const {
        if (objects != other.objects || cycle != other.cycle ||
            edges != other.edges)
            return false;
        for (int i = 0; i < objects; ++i)
            if (kind[i] != other.kind[i] || idA[i] != other.idA[i] ||
                idB[i] != other.idB[i])
                return false;
        return true;
    }
};

struct CaseHash {
    size_t operator()(const Case& c) const {
        uint64_t h = 1469598103934665603ull;
        auto mix = [&h](uint64_t v) {
            h ^= v;
            h *= 1099511628211ull;
        };
        mix(c.objects | (uint64_t(c.cycle) << 8));
        for (int i = 0; i < c.objects; ++i)
            mix(c.kind[i] | (uint64_t(c.idA[i]) << 8) |
                (uint64_t(c.idB[i]) << 16));
        for (auto& e : c.edges) mix(e.first | (uint64_t(e.second) << 8));
        return size_t(h);
    }
};

int tokenCount(const Case& c) {
    int n = 0;
    for (int i = 0; i < c.objects; ++i) n += c.kind[i] != 1;
    return n;
}

bool hasGap(const Case& c) {
    for (int i = 0; i < c.objects; ++i)
        if (c.kind[i] == 1) return true;
    return false;
}

bool isSink(const Case& c) { return tokenCount(c) == 1 && !hasGap(c); }

// ---- canonicalization -----------------------------------------------------

// Renumber ids by first occurrence in the token stream, merge adjacent gaps,
// drop leading gaps only when the case is nonterminal (leading gaps are
// invalid; construction never produces them for stable states), drop all
// gaps for cycle cases, sort edges. Raises via return=false on structural
// violations (used as assertions).
bool canonicalize(Case& c) {
    std::array<int, MAX_IDS> remap;
    remap.fill(-1);
    int next = 0;
    Case out;
    out.cycle = c.cycle;
    for (int i = 0; i < c.objects; ++i) {
        if (c.kind[i] == 1) {
            if (c.cycle) continue;
            if (out.objects == 0) continue;  // canonical drops leading gaps
            if (out.kind[out.objects - 1] == 1) continue;  // merge adjacent
            out.kind[out.objects] = 1;
            out.idA[out.objects] = out.idB[out.objects] = 0;
            ++out.objects;
            continue;
        }
        int a = c.idA[i], b = c.idB[i];
        if (remap[a] < 0) remap[a] = next++;
        if (c.kind[i] == 3 && remap[b] < 0) remap[b] = next++;
        out.kind[out.objects] = c.kind[i];
        out.idA[out.objects] = uint8_t(remap[a]);
        out.idB[out.objects] = c.kind[i] == 3 ? uint8_t(remap[b]) : uint8_t(remap[a]);
        ++out.objects;
        if (out.objects > MAX_OBJECTS) return false;
    }
    if (out.objects == 0) return false;
    if (out.kind[0] == 1) return false;  // must be top-anchored
    out.edges.reserve(c.edges.size());
    for (auto& e : c.edges) {
        int a = remap[e.first], b = remap[e.second];
        if (a < 0 || b < 0) return false;
        out.edges.emplace_back(uint8_t(std::min(a, b)), uint8_t(std::max(a, b)));
    }
    std::sort(out.edges.begin(), out.edges.end());
    out.edges.erase(std::unique(out.edges.begin(), out.edges.end()),
                    out.edges.end());
    c = out;
    return true;
}

// ---- structural helpers ---------------------------------------------------

void capacities(const Case& c, std::array<int, MAX_IDS>& room, int& maxId) {
    room.fill(-1);
    maxId = -1;
    for (int i = 0; i < c.objects; ++i) {
        if (c.kind[i] == 1) continue;
        if (c.kind[i] == 2) {
            room[c.idA[i]] = 2;
            maxId = std::max(maxId, int(c.idA[i]));
        } else {
            room[c.idA[i]] = 1;
            room[c.idB[i]] = 1;
            maxId = std::max({maxId, int(c.idA[i]), int(c.idB[i])});
        }
    }
    for (auto& e : c.edges) {
        room[e.first] -= 1;
        room[e.second] -= 1;
    }
}

// Components and cyclomatic number of the endpoint multigraph (block
// interiors plus declared edges plus one optional extra edge).
void graphComponents(const Case& c, int extraA, int extraB, int& components,
                     int& cycles) {
    std::array<int, MAX_IDS> parent;
    parent.fill(-1);
    std::vector<int> nodes;
    for (int i = 0; i < c.objects; ++i) {
        if (c.kind[i] == 1) continue;
        if (parent[c.idA[i]] < 0) {
            parent[c.idA[i]] = c.idA[i];
            nodes.push_back(c.idA[i]);
        }
        if (c.kind[i] == 3 && parent[c.idB[i]] < 0) {
            parent[c.idB[i]] = c.idB[i];
            nodes.push_back(c.idB[i]);
        }
    }
    std::function<int(int)> find = [&](int x) {
        while (parent[x] != x) {
            parent[x] = parent[parent[x]];
            x = parent[x];
        }
        return x;
    };
    int edgeCount = 0;
    int merges = 0;
    auto addEdge = [&](int a, int b) {
        ++edgeCount;
        int ra = find(a), rb = find(b);
        if (ra != rb) {
            parent[ra] = rb;
            ++merges;
        }
    };
    for (int i = 0; i < c.objects; ++i)
        if (c.kind[i] == 3) addEdge(c.idA[i], c.idB[i]);
    for (auto& e : c.edges) addEdge(e.first, e.second);
    if (extraA >= 0) addEdge(extraA, extraB);
    components = int(nodes.size()) - merges;
    cycles = edgeCount - merges;
}

// Classify adding edge (a,b): 0 = no cycle, 1 = spanning cycle, -1 = illegal.
int closureKind(const Case& c, int a, int b) {
    int components, cycles;
    graphComponents(c, a, b, components, cycles);
    if (cycles == 0) return 0;
    if (cycles == 1 && components == 1) return 1;
    return -1;
}

// ---- weights --------------------------------------------------------------

struct Weights {
    int64_t singleton, block, flipCost, scale = 64;
    bool clean = false;  // PR #9 separation: flips priced alone,
                         // zero-flip actions bounded by a stall budget
    int64_t mergeDrop(bool leftS, bool rightS) const {
        if (leftS && rightS) return (2 * singleton - block) * scale;
        if (leftS || rightS) return singleton * scale;
        return block * scale;
    }
    int64_t flipCharge() const { return flipCost * scale; }
    int64_t microCharge() const { return clean ? 0 : 8; }
    int64_t terminalCredit() const { return 4 * flipCharge(); }
};

// ---- outcome construction -------------------------------------------------

struct Outcome {
    Case c;
    int64_t drop;
};

struct Action {
    uint8_t kindTag;  // 0 flip, 1 observe, 2 forget
    uint8_t argument;
    int64_t cost;
    std::vector<Outcome> outcomes;
};

void pushOutcome(std::vector<Outcome>& out, Case c, int64_t drop) {
    if (!canonicalize(c)) {
        std::fprintf(stderr, "canonicalize failed in outcome\n");
        std::abort();
    }
    for (auto& o : out)
        if (o.c == c) {
            o.drop = std::min(o.drop, drop);  // adversary keeps the worse
            return;
        }
    out.push_back({std::move(c), drop});
}

// Reveal resolution: while the working sequence has a leading gap, branch on
// empty / fresh singleton / fresh block. At most one leading gap can occur.
void resolveReveals(const Case& base, const Case& work, int64_t drop,
                    int freshBase, std::vector<Outcome>& out) {
    (void)base;
    if (work.objects == 0) std::abort();
    if (work.kind[0] != 1) {
        pushOutcome(out, work, drop);
        return;
    }
    // empty branch
    Case empty = work;
    std::copy(work.kind.begin() + 1, work.kind.begin() + work.objects,
              empty.kind.begin());
    std::copy(work.idA.begin() + 1, work.idA.begin() + work.objects,
              empty.idA.begin());
    std::copy(work.idB.begin() + 1, work.idB.begin() + work.objects,
              empty.idB.begin());
    empty.objects = work.objects - 1;
    if (empty.objects == 0 || empty.kind[0] == 1) std::abort();
    pushOutcome(out, empty, drop);
    // fresh singleton / fresh block on top, remainder gap follows
    for (int shape = 2; shape <= 3; ++shape) {
        Case fresh = work;
        // shift right by one to make room: [token, gap(rest of old lead), ...]
        for (int i = work.objects; i >= 1; --i) {
            fresh.kind[i] = work.kind[i - 1];
            fresh.idA[i] = work.idA[i - 1];
            fresh.idB[i] = work.idB[i - 1];
        }
        fresh.objects = work.objects + 1;
        fresh.kind[0] = uint8_t(shape);
        fresh.idA[0] = uint8_t(freshBase);
        fresh.idB[0] = uint8_t(shape == 3 ? freshBase + 1 : freshBase);
        // slot 1 is the remainder gap (was the old leading gap)
        fresh.kind[1] = 1;
        pushOutcome(out, fresh, drop);
    }
}

// Remove edge (a,b) if present.
void dropEdge(Case& c, int a, int b) {
    auto key = std::make_pair(uint8_t(std::min(a, b)), uint8_t(std::max(a, b)));
    c.edges.erase(std::remove(c.edges.begin(), c.edges.end(), key),
                  c.edges.end());
}

bool hasEdge(const Case& c, int a, int b) {
    auto key = std::make_pair(uint8_t(std::min(a, b)), uint8_t(std::max(a, b)));
    return std::find(c.edges.begin(), c.edges.end(), key) != c.edges.end();
}

// Build the post-flip working sequence: reversed prefix + suffix, with the
// landing token at position cut-1. Returns false for a symbolic no-op.
bool buildFlip(const Case& c, int cut, Case& work) {
    work = c;
    work.edges = c.edges;
    for (int i = 0; i < cut; ++i) {
        int src = cut - 1 - i;
        work.kind[i] = c.kind[src];
        if (c.kind[src] == 3) {
            work.idA[i] = c.idB[src];
            work.idB[i] = c.idA[src];
        } else {
            work.idA[i] = c.idA[src];
            work.idB[i] = c.idB[src];
        }
    }
    bool same = true;
    for (int i = 0; i < c.objects && same; ++i)
        if (work.kind[i] != c.kind[i] || work.idA[i] != c.idA[i] ||
            work.idB[i] != c.idB[i])
            same = false;
    return !same;
}

// Merge work[index] with work[index+1] (positionally adjacent tokens),
// consuming any declared edge between the meeting endpoints.
void mergeAt(Case& w, int index) {
    int meetA = w.idB[index];
    int meetB = w.idA[index + 1];
    dropEdge(w, meetA, meetB);
    w.idB[index] = w.idB[index + 1];
    w.kind[index] = 3;
    if (w.idA[index] == w.idB[index]) w.kind[index] = 2;  // cannot happen
    for (int i = index + 1; i + 1 < w.objects; ++i) {
        w.kind[i] = w.kind[i + 1];
        w.idA[i] = w.idA[i + 1];
        w.idB[i] = w.idB[i + 1];
    }
    --w.objects;
}

void flipAction(const Case& c, int cut, const Weights& wt,
                std::vector<Action>& actions) {
    Case work;
    if (!buildFlip(c, cut, work)) return;
    std::array<int, MAX_IDS> room;
    int maxId;
    capacities(c, room, maxId);
    int freshBase = maxId + 1;
    int landing = cut - 1;                 // reversed old top token
    bool landingS = work.kind[landing] == 2;
    int landingLow = work.idB[landing];    // old top-facing endpoint
    Action action;
    action.kindTag = 0;
    action.argument = uint8_t(cut);
    action.cost = wt.flipCharge();
    auto emit = [&](const Case& branch, int64_t drop, bool closed) {
        if (c.cycle || closed) {
            Case cy = branch;
            cy.cycle = true;
            if (!canonicalize(cy)) std::abort();
            pushOutcome(action.outcomes, cy, drop);
        } else {
            resolveReveals(c, branch, drop, freshBase + 2, action.outcomes);
        }
    };

    auto junctionWithToken = [&](int tokenIndex, bool throughEmptyGap) {
        // Merge landing with work[tokenIndex]; if throughEmptyGap, the gap at
        // landing+1 dissolves first.
        int meet = work.idA[tokenIndex];
        bool meetS = work.kind[tokenIndex] == 2;
        int64_t drop = wt.mergeDrop(landingS, meetS);
        auto buildMerged = [&](Case& m) {
            m = work;
            if (throughEmptyGap) {
                // remove the empty gap between landing and the token
                for (int i = landing + 1; i + 1 < m.objects; ++i) {
                    m.kind[i] = m.kind[i + 1];
                    m.idA[i] = m.idA[i + 1];
                    m.idB[i] = m.idB[i + 1];
                }
                --m.objects;
            }
            mergeAt(m, landing);
        };
        if (hasEdge(c, landingLow, meet)) {
            Case merged;
            buildMerged(merged);
            emit(merged, drop, false);
            return;
        }
        if (room[landingLow] > 0 && room[meet] > 0) {
            int kindOf = closureKind(c, landingLow, meet);
            if (kindOf == 0) {
                Case merged;
                buildMerged(merged);
                emit(merged, drop, false);
            } else if (kindOf == 1) {
                Case merged;
                buildMerged(merged);
                emit(merged, drop, true);
            }
        }
    };

    if (cut == c.objects) {
        emit(work, 0, false);
    } else if (work.kind[cut] == 1) {
        // gap below the landing token
        emit(work, 0, false);  // no extension
        if (room[landingLow] > 0) {
            for (int shape = 2; shape <= 3; ++shape) {
                Case ext = work;
                ext.idB[landing] = uint8_t(shape == 3 ? freshBase + 1 : freshBase);
                ext.kind[landing] = 3;
                emit(ext, wt.mergeDrop(landingS, shape == 2), false);
            }
        }
        if (cut + 1 < c.objects) {
            if (work.kind[cut + 1] == 1) std::abort();
            junctionWithToken(cut + 1, true);
        }
    } else {
        if (!hasEdge(c, landingLow, work.idA[cut])) emit(work, 0, false);
        junctionWithToken(cut, false);
    }
    if (!action.outcomes.empty()) actions.push_back(std::move(action));
}

void observeAction(const Case& c, int endpoint, const Weights& wt,
                   std::vector<Action>& actions) {
    std::array<int, MAX_IDS> room;
    int maxId;
    capacities(c, room, maxId);
    if (room[endpoint] <= 0) return;
    Action action;
    action.kindTag = 1;
    action.argument = uint8_t(endpoint);
    action.cost = wt.microCharge();

    // neighbor at a tracked endpoint with free capacity
    for (int other = 0; other <= maxId; ++other) {
        if (other == endpoint || room[other] <= 0) continue;
        if (hasEdge(c, endpoint, other)) continue;
        int kindOf = closureKind(c, endpoint, other);
        if (kindOf < 0) continue;
        Case child = c;
        child.edges.emplace_back(uint8_t(std::min(endpoint, other)),
                                 uint8_t(std::max(endpoint, other)));
        std::sort(child.edges.begin(), child.edges.end());
        if (kindOf == 1) child.cycle = true;
        if (!canonicalize(child)) continue;
        pushOutcome(action.outcomes, child, 0);
    }
    // neighbor fresh inside one of the gaps: singleton or block, either end
    int w = maxId + 1, x = maxId + 2;
    for (int gap = 0; gap < c.objects; ++gap) {
        if (c.kind[gap] != 1) continue;
        struct Shape { int kind, a, b; } shapes[3] = {
            {2, w, w}, {3, w, x}, {3, x, w}};
        for (auto& s : shapes) {
            Case child = c;
            // replace gap with gap, token, gap
            for (int i = c.objects - 1; i > gap; --i) {
                child.kind[i + 2] = c.kind[i];
                child.idA[i + 2] = c.idA[i];
                child.idB[i + 2] = c.idB[i];
            }
            child.objects = c.objects + 2;
            child.kind[gap] = 1;
            child.kind[gap + 1] = uint8_t(s.kind);
            child.idA[gap + 1] = uint8_t(s.a);
            child.idB[gap + 1] = uint8_t(s.b);
            child.kind[gap + 2] = 1;
            child.edges.emplace_back(uint8_t(std::min(endpoint, w)),
                                     uint8_t(std::max(endpoint, w)));
            std::sort(child.edges.begin(), child.edges.end());
            if (!canonicalize(child)) continue;
            pushOutcome(action.outcomes, child, 0);
        }
    }
    if (!action.outcomes.empty()) actions.push_back(std::move(action));
}

void forgetAction(const Case& c, int index, std::vector<Action>& actions, int64_t wtMicro) {
    Action action;
    action.kindTag = 2;
    action.argument = uint8_t(index);
    action.cost = wtMicro;
    Case child = c;
    int a = c.idA[index], b = c.idB[index];
    child.kind[index] = 1;
    child.edges.erase(
        std::remove_if(child.edges.begin(), child.edges.end(),
                       [&](auto& e) {
                           return e.first == a || e.second == a ||
                                  e.first == b || e.second == b;
                       }),
        child.edges.end());
    if (!canonicalize(child)) std::abort();
    pushOutcome(action.outcomes, child, 0);
    actions.push_back(std::move(action));
}

std::vector<Action> enumerateActions(const Case& c, const Weights& wt,
                                     int tokenCap) {
    std::vector<Action> actions;
    if (isSink(c)) return actions;
    int count = tokenCount(c);
    if (count > tokenCap) {
        for (int i = 1; i < c.objects; ++i)
            if (c.kind[i] != 1) forgetAction(c, i, actions, wt.microCharge());
        return actions;
    }
    if (!c.cycle) {
        std::array<int, MAX_IDS> room;
        int maxId;
        capacities(c, room, maxId);
        for (int e = 0; e <= maxId; ++e)
            if (room[e] > 0) observeAction(c, e, wt, actions);
        for (int i = 1; i < c.objects; ++i)
            if (c.kind[i] != 1) forgetAction(c, i, actions, wt.microCharge());
    }
    for (int cut = 1; cut <= c.objects; ++cut) flipAction(c, cut, wt, actions);
    return actions;
}

// ---- serialization (matches the Python TSV token grammar) -----------------

std::string formatCase(const Case& c) {
    std::ostringstream out;
    for (int i = 0; i < c.objects; ++i) {
        if (i) out << ';';
        if (c.kind[i] == 1)
            out << 'g';
        else
            out << int(c.idA[i]) << ',' << int(c.idB[i]);
    }
    out << '|';
    for (size_t i = 0; i < c.edges.size(); ++i) {
        if (i) out << ',';
        out << int(c.edges[i].first) << '-' << int(c.edges[i].second);
    }
    out << '|' << (c.cycle ? "cycle" : "");
    return out.str();
}

bool parseCase(const std::string& text, Case& c) {
    c = Case{};
    size_t bar1 = text.find('|');
    size_t bar2 = text.find('|', bar1 + 1);
    if (bar1 == std::string::npos || bar2 == std::string::npos) return false;
    std::string tokens = text.substr(0, bar1);
    std::string edges = text.substr(bar1 + 1, bar2 - bar1 - 1);
    std::string marker = text.substr(bar2 + 1);
    c.cycle = marker == "cycle";
    std::stringstream ts(tokens);
    std::string item;
    while (std::getline(ts, item, ';')) {
        if (c.objects >= MAX_OBJECTS) return false;
        if (item == "g") {
            c.kind[c.objects++] = 1;
        } else {
            size_t comma = item.find(',');
            int a = std::stoi(item.substr(0, comma));
            int b = std::stoi(item.substr(comma + 1));
            c.kind[c.objects] = a == b ? 2 : 3;
            c.idA[c.objects] = uint8_t(a);
            c.idB[c.objects] = uint8_t(b);
            ++c.objects;
        }
    }
    if (!edges.empty()) {
        std::stringstream es(edges);
        while (std::getline(es, item, ',')) {
            size_t dash = item.find('-');
            int a = std::stoi(item.substr(0, dash));
            int b = std::stoi(item.substr(dash + 1));
            c.edges.emplace_back(uint8_t(std::min(a, b)),
                                 uint8_t(std::max(a, b)));
        }
    }
    std::sort(c.edges.begin(), c.edges.end());
    return true;
}

Case rootSingleton() {
    Case c;
    c.objects = 2;
    c.kind[0] = 2;
    c.idA[0] = c.idB[0] = 0;
    c.kind[1] = 1;
    return c;
}

Case rootBlock() {
    Case c;
    c.objects = 2;
    c.kind[0] = 3;
    c.idA[0] = 0;
    c.idB[0] = 1;
    c.kind[1] = 1;
    return c;
}

// ---- cross-validation protocol -------------------------------------------
// stdin lines:  enum <A> <B> <c> <cap> <case>
// stdout: one line per action: kind:arg cost then outcomes as case=drop;...
int runXval() {
    std::string line;
    while (std::getline(std::cin, line)) {
        std::istringstream in(line);
        std::string command;
        in >> command;
        if (command == "enum") {
            Weights wt{};
            int cap;
            in >> wt.singleton >> wt.block >> wt.flipCost >> cap;
            std::string caseText;
            in >> caseText;
            Case c;
            if (!parseCase(caseText, c)) {
                std::cout << "ERR parse\n" << std::flush;
                continue;
            }
            auto actions = enumerateActions(c, wt, cap);
            std::cout << "ACTIONS " << actions.size() << "\n";
            for (auto& a : actions) {
                const char* names[3] = {"flip", "observe", "forget"};
                std::cout << names[a.kindTag] << ':' << int(a.argument) << ' '
                          << a.cost;
                for (auto& o : a.outcomes)
                    std::cout << ' ' << formatCase(o.c) << '=' << o.drop;
                std::cout << "\n";
            }
            std::cout << "END\n" << std::flush;
        } else if (command == "quit") {
            break;
        }
    }
    return 0;
}

// ---- lazy solver ----------------------------------------------------------

struct LazyState {
    Case c;
    bool sink = false;
    bool explored = false;
    int64_t low = 0, high = 0;
    std::vector<std::pair<int64_t, std::vector<std::pair<int32_t, int64_t>>>>
        actions;  // (cost, [(target, weight)])
    std::vector<std::pair<uint8_t, uint8_t>> actionMeta;  // (kindTag, argument)
    std::vector<int32_t> incoming;
};

struct LazySolver {
    Weights wt;
    int tokenCap;
    int64_t creditCap, top;
    std::vector<LazyState> states;
    std::unordered_map<Case, int32_t, CaseHash> ids;
    int32_t roots[2];

    LazySolver(Weights weights, int cap, int64_t credit)
        : wt(weights), tokenCap(cap), creditCap(credit), top(credit + 1) {
        if (wt.clean) {
            // values pack (credit q, stall s) as q*128 + s, s in [0,64]
            creditCap = credit * 128 + 64;
            top = (credit + 1) * 128;
        }
        roots[0] = intern(rootSingleton());
        roots[1] = intern(rootBlock());
    }

    int64_t packedTerminal() const {
        return wt.clean ? wt.terminalCredit() * 128 : wt.terminalCredit();
    }

    // Clean transfer: zero-flip actions advance the stall component
    // (bounded, reset by flips); flips price the credit component alone.
    int64_t cleanTransfer(bool zeroFlip, int64_t vOut, int64_t weight) const {
        if (zeroFlip) {
            if ((vOut & 127) >= 64) return top;
            return vOut + 1;
        }
        int64_t q = (vOut >> 7) - weight;
        return (q < 0 ? 0 : q) << 7;
    }

    // ---- exact adversary-side strategy iteration --------------------
    //
    // Fixing one adversarial outcome for every (state, action) pair leaves a
    // one-player minimum-energy problem. Its least fixed point is evaluated
    // by monotone work-list lifting. Replacing a selected outcome by one
    // whose transfer is strictly larger at the current valuation can only
    // increase that least fixed point. When no such replacement remains,
    // the valuation satisfies the original min-action/max-outcome Bellman
    // equation and is therefore the exact least fixed point.
    //
    // Unexplored targets are TOP here. A finite root value consequently
    // describes a genuinely closed policy and can be emitted directly for
    // the independent verifier. This is the missing fail-closed property of
    // the two earlier strategy-improvement experiments.
    std::vector<std::vector<int32_t>> advPick;

    int64_t transferOne(int64_t cost, int64_t vOut, int64_t weight) const {
        int64_t req = wt.clean ? cleanTransfer(cost < wt.scale, vOut, weight)
                               : vOut - weight;
        return req < 0 ? 0 : req;
    }

    void initializeAdversaryPolicy() {
        advPick.resize(states.size());
        for (size_t i = 0; i < states.size(); ++i) {
            auto& s = states[i];
            if (!s.explored || s.sink) continue;
            if (advPick[i].size() != s.actions.size())
                advPick[i].assign(s.actions.size(), 0);
            for (size_t a = 0; a < s.actions.size(); ++a)
                if (s.actions[a].second.empty()) advPick[i][a] = -1;
        }
    }

    int64_t evaluateAdversaryPolicy(
        std::vector<int64_t>& val, bool initialize,
        const std::vector<int32_t>& seeds = {}) {
        if (initialize) {
            val.assign(states.size(), top);
            for (size_t i = 0; i < states.size(); ++i) {
                if (states[i].sink)
                    val[i] = packedTerminal();
                else if (states[i].explored)
                    val[i] = 0;
            }
        }

        std::deque<int32_t> pending;
        std::vector<uint8_t> queued(states.size(), 0);
        auto enqueue = [&](int32_t index) {
            if (index < 0 || index >= int32_t(states.size()) || queued[index])
                return;
            queued[index] = 1;
            pending.push_back(index);
        };
        if (initialize) {
            for (size_t i = 0; i < states.size(); ++i)
                if (states[i].explored && !states[i].sink)
                    enqueue(int32_t(i));
        } else {
            for (int32_t index : seeds) enqueue(index);
        }

        int64_t lifts = 0;
        while (!pending.empty()) {
            int32_t index = pending.front();
            pending.pop_front();
            queued[index] = 0;
            auto& s = states[index];
            if (s.sink || !s.explored) continue;

            int64_t best = top;
            for (size_t a = 0; a < s.actions.size(); ++a) {
                auto& [cost, edges] = s.actions[a];
                int32_t pick = advPick[index][a];
                if (pick < 0 || pick >= int32_t(edges.size())) continue;
                auto [target, weight] = edges[size_t(pick)];
                int64_t required = val[target] > creditCap
                                       ? top
                                       : transferOne(cost, val[target], weight);
                best = std::min(best, required);
            }
            if (best > creditCap) best = top;
            if (best > val[index]) {
                val[index] = best;
                ++lifts;
                for (int32_t parent : s.incoming) enqueue(parent);
            }
        }
        return lifts;
    }

    std::vector<int32_t> improveAdversary(
        const std::vector<int64_t>& val) {
        std::vector<int32_t> changedSources;
        std::vector<uint8_t> changed(states.size(), 0);
        for (size_t i = 0; i < states.size(); ++i) {
            auto& s = states[i];
            if (s.sink || !s.explored) continue;
            for (size_t a = 0; a < s.actions.size(); ++a) {
                auto& [cost, edges] = s.actions[a];
                if (edges.empty()) continue;
                int32_t cur = advPick[i][a];
                int64_t curV = val[edges[size_t(cur)].first] > creditCap
                                   ? top
                                   : transferOne(cost,
                                                 val[edges[size_t(cur)].first],
                                                 edges[size_t(cur)].second);
                for (size_t o = 0; o < edges.size(); ++o) {
                    int64_t v = val[edges[o].first] > creditCap
                                    ? top
                                    : transferOne(cost, val[edges[o].first],
                                                  edges[o].second);
                    if (v > curV) {
                        advPick[i][a] = int32_t(o);
                        curV = v;
                        if (!changed[i]) {
                            changed[i] = 1;
                            changedSources.push_back(int32_t(i));
                        }
                    }
                }
            }
        }
        return changedSources;
    }

    int solveHighStrategyIteration() {
        initializeAdversaryPolicy();
        std::vector<int64_t> val;
        int64_t totalLifts = evaluateAdversaryPolicy(val, true);
        int phases = 0;
        while (true) {
            std::vector<int32_t> changed = improveAdversary(val);
            if (changed.empty()) break;
            ++phases;
            totalLifts += evaluateAdversaryPolicy(val, false, changed);
            if (phases % 16 == 0)
                std::fprintf(stderr,
                             "si phases=%d states=%zu lifts=%lld roots=%lld,%lld\n",
                             phases, states.size(), (long long)totalLifts,
                             (long long)val[roots[0]],
                             (long long)val[roots[1]]);
        }
        for (size_t i = 0; i < states.size(); ++i) states[i].high = val[i];
        std::fprintf(stderr,
                     "si fixed phases=%d states=%zu lifts=%lld roots=%lld,%lld\n",
                     phases, states.size(), (long long)totalLifts,
                     (long long)states[roots[0]].high,
                     (long long)states[roots[1]].high);
        return phases;
    }

    std::string runStrategyImprovement(int64_t exploreBudget, int batch) {
        int rounds = 0;
        int64_t nextHighCheck = 100000;
        while (true) {
            ++rounds;
            auto frontier = frontierUnderLow(batch);
            if (frontier.empty())
                for (size_t i = 0; i < states.size(); ++i)
                    if (!states[i].explored && !states[i].sink) {
                        frontier.push_back(int32_t(i));
                        if (int(frontier.size()) >= batch) break;
                    }
            bool exhausted = frontier.empty();
            for (auto f : frontier) expand(f);
            std::vector<int32_t> touched(frontier.begin(), frontier.end());
            liftLow(touched);
            if (infeasibleLow()) return "infeasible";
            if (exhausted || int64_t(states.size()) >= nextHighCheck ||
                int64_t(states.size()) > exploreBudget) {
                solveHighStrategyIteration();
                if (feasibleHigh()) return "feasible";
                if (exhausted) return "infeasible";
                if (int64_t(states.size()) > exploreBudget) return "budget";
                // An exact TOP result says that this explored region cannot
                // close a certificate. Grow it materially before paying for
                // another full strategy evaluation. This backoff is crucial
                // on genuinely infeasible rungs and does not affect either
                // verdict.
                nextHighCheck = std::max<int64_t>(
                    int64_t(states.size()) + batch,
                    (3 * int64_t(states.size())) / 2);
            }
            if (rounds % 64 == 0)
                std::fprintf(stderr, "si progress rounds=%d explored=%zu\n",
                             rounds, states.size());
        }
    }

    int32_t intern(Case c) {
        if (!canonicalize(c)) std::abort();
        auto it = ids.find(c);
        if (it != ids.end()) return it->second;
        int32_t index = int32_t(states.size());
        ids.emplace(c, index);
        LazyState s;
        s.c = c;
        s.sink = isSink(c);
        s.high = s.sink ? packedTerminal() : top;
        s.low = s.sink ? packedTerminal() : 0;
        states.push_back(std::move(s));
        return index;
    }

    void expand(int32_t index) {
        if (states[index].explored || states[index].sink) return;
        auto actions = enumerateActions(states[index].c, wt, tokenCap);
        auto& s = states[index];
        for (auto& a : actions) {
            std::vector<std::pair<int32_t, int64_t>> edges;
            edges.reserve(a.outcomes.size());
            for (auto& o : a.outcomes) {
                int32_t t = intern(o.c);
                edges.emplace_back(t, o.drop - a.cost);
                states[t].incoming.push_back(index);
            }
            states[index].actions.emplace_back(a.cost, std::move(edges));
            states[index].actionMeta.emplace_back(a.kindTag, a.argument);
        }
        states[index].explored = true;
        states[index].high = 0;  // priced from scratch by the next lift
        (void)s;
    }

    void liftLow(std::vector<int32_t> seeds) {
        // The optimistic measure is only guidance and a lower bound, so the
        // lifting rounds are budgeted like the Python implementation: cutting
        // it short never invalidates a certificate.
        std::deque<int32_t> pending(seeds.begin(), seeds.end());
        std::vector<uint8_t> queued(states.size(), 0);
        for (auto s : seeds)
            if (s < int32_t(queued.size())) queued[s] = 1;
        int64_t rounds = 0;
        int64_t budget = 64 * (int64_t(states.size()) + 64);
        while (!pending.empty() && ++rounds <= budget) {
            int32_t index = pending.front();
            pending.pop_front();
            if (index < int32_t(queued.size())) queued[index] = 0;
            auto& s = states[index];
            if (s.sink || !s.explored) continue;
            int64_t best = -1;
            for (auto& [cost, edges] : s.actions) {
                int64_t worst = 0;
                for (auto& [t, weight] : edges) {
                    int64_t v = (!states[t].explored && !states[t].sink)
                                    ? 0
                                    : states[t].low;
                    if (v > creditCap) {
                        worst = -1;
                        break;
                    }
                    worst = std::max(
                        worst, wt.clean
                                   ? cleanTransfer(cost < wt.scale, v, weight)
                                   : v - weight);
                }
                if (worst >= 0 && (best < 0 || worst < best)) best = worst;
            }
            int64_t value = (best < 0 || best > creditCap) ? top : best;
            if (value > s.low) {
                s.low = value;
                for (auto p : s.incoming) {
                    if (p < int32_t(queued.size()) && !queued[p]) {
                        queued[p] = 1;
                        pending.push_back(p);
                    }
                }
            }
        }
    }

    // Greatest-fixpoint safety screen, worklist form: W = explored states
    // with some action whose outcomes all stay in W or sinks. Per action we
    // count outcomes currently outside W; a state leaves W when every action
    // has a positive counter, and departures propagate through incoming
    // edges. Total cost is linear in edges touched, not passes times edges.
    bool booleanScreen() {
        size_t count = states.size();
        std::vector<uint8_t> inW(count, 0);
        for (size_t i = 0; i < count; ++i)
            inW[i] = states[i].sink || states[i].explored;
        // Per-state: number of actions still viable; per action: outcomes out.
        std::vector<std::vector<int32_t>> outCounts(count);
        std::vector<int32_t> viable(count, 0);
        std::deque<int32_t> falling;
        for (size_t i = 0; i < count; ++i) {
            if (!inW[i] || states[i].sink) continue;
            auto& acts = states[i].actions;
            outCounts[i].resize(acts.size());
            for (size_t a = 0; a < acts.size(); ++a) {
                int32_t bad = 0;
                for (auto& [t2, w2] : acts[a].second)
                    if (!inW[t2]) ++bad;
                outCounts[i][a] = bad;
                if (bad == 0) ++viable[i];
            }
            if (viable[i] == 0) {
                inW[i] = 0;
                falling.push_back(int32_t(i));
            }
        }
        while (!falling.empty()) {
            int32_t fell = falling.front();
            falling.pop_front();
            for (auto parent : states[fell].incoming) {
                if (!inW[parent] || states[parent].sink) continue;
                auto& acts = states[parent].actions;
                bool changedParent = false;
                for (size_t a = 0; a < acts.size(); ++a) {
                    for (auto& [t2, w2] : acts[a].second) {
                        if (t2 == fell) {
                            if (outCounts[parent][a] == 0) {
                                --viable[parent];
                                changedParent = true;
                            }
                            ++outCounts[parent][a];
                        }
                    }
                }
                if (changedParent && viable[parent] == 0) {
                    inW[parent] = 0;
                    falling.push_back(parent);
                }
            }
        }
        return inW[roots[0]] && inW[roots[1]];
    }

    void solveHighPhase(bool microFree) {
        size_t count = states.size();
        std::deque<int32_t> pending;
        std::vector<uint8_t> queued(count, 1);
        for (size_t i = 0; i < count; ++i) pending.push_back(int32_t(i));
        std::vector<int32_t> liftCounts(count, 0);
        int64_t processed = 0;
        int64_t liftLimit =
            microFree ? int64_t(8 * count + 64)
                      : creditCap + int64_t(8 * count + 64);
        while (!pending.empty()) {
            if (++processed % 50000000 == 0)
                std::fprintf(stderr,
                             "highphase processed=%lld pending=%zu\n",
                             (long long)processed, pending.size());
            int32_t index = pending.front();
            pending.pop_front();
            queued[index] = 0;
            auto& s = states[index];
            if (s.sink || !s.explored) continue;
            if (s.high > creditCap) continue;
            int64_t best = -1;
            for (auto& [cost, edges] : s.actions) {
                int64_t delta = (microFree && cost < wt.scale) ? cost : 0;
                int64_t worst = 0;
                for (auto& [t, weight] : edges) {
                    int64_t v = states[t].high;
                    if (v > creditCap) {
                        worst = -1;
                        break;
                    }
                    worst = std::max(
                        worst, wt.clean
                                   ? cleanTransfer(cost < wt.scale, v, weight)
                                   : v - (weight + delta));
                }
                if (worst >= 0 && (best < 0 || worst < best)) best = worst;
            }
            int64_t value = (best < 0 || best > creditCap) ? top : best;
            if (value > s.high) {
                if (++liftCounts[index] > liftLimit) value = top;
                s.high = value;
                for (auto p : s.incoming) {
                    if (!queued[p]) {
                        queued[p] = 1;
                        pending.push_back(p);
                    }
                }
            }
        }
    }

    void solveHigh(bool microFree, bool cold = true) {
        // Cold: re-initialize and solve from scratch (least fixpoint).
        // Warm: lift from the previous measures. Any fixpoint whose roots
        // stay under the cap is a valid credit assignment (and the emitted
        // certificate is verified independently anyway); warmth can only
        // delay infeasibility detection, so a periodic cold solve backstops
        // drift.
        if (cold)
            for (auto& s : states)
                s.high = s.sink ? packedTerminal() : (s.explored ? 0 : top);
        solveHighPhase(true);
        if (!microFree) solveHighPhase(false);
    }

    std::vector<int32_t> frontierUnderLow(int limit) {
        std::vector<int32_t> found;
        std::vector<uint8_t> seen(states.size(), 0);
        std::deque<int32_t> queue{roots[0], roots[1]};
        while (!queue.empty() && int(found.size()) < limit) {
            int32_t index = queue.front();
            queue.pop_front();
            if (index >= int32_t(seen.size()) || seen[index]) continue;
            seen[index] = 1;
            auto& s = states[index];
            if (s.sink) continue;
            if (!s.explored) {
                found.push_back(index);
                continue;
            }
            int64_t bestValue = -1;
            const std::vector<std::pair<int32_t, int64_t>>* bestEdges = nullptr;
            for (auto& [cost, edges] : s.actions) {
                int64_t worst = 0;
                for (auto& [t, weight] : edges) {
                    int64_t v = (!states[t].explored && !states[t].sink)
                                    ? 0
                                    : states[t].low;
                    if (v > creditCap) {
                        worst = -1;
                        break;
                    }
                    worst = std::max(
                        worst, wt.clean
                                   ? cleanTransfer(cost < wt.scale, v, weight)
                                   : v - weight);
                }
                if (worst < 0) continue;
                if (bestValue < 0 || worst < bestValue) {
                    bestValue = worst;
                    bestEdges = &edges;
                }
            }
            if (!bestEdges) continue;
            for (auto& [t, weight] : *bestEdges)
                if (t < int32_t(seen.size()) && !seen[t]) queue.push_back(t);
        }
        return found;
    }

    bool feasibleHigh() {
        return states[roots[0]].high <= creditCap &&
               states[roots[1]].high <= creditCap;
    }
    bool infeasibleLow() {
        return states[roots[0]].low > creditCap ||
               states[roots[1]].low > creditCap;
    }

    std::string run(int64_t exploreBudget, int batch) {
        int rounds = 0;
        int checks = 0;
        while (true) {
            ++rounds;
            auto frontier = frontierUnderLow(batch);
            if (frontier.empty()) {
                for (size_t i = 0; i < states.size(); ++i)
                    if (!states[i].explored && !states[i].sink)
                        frontier.push_back(int32_t(i));
                if (int(frontier.size()) > batch) frontier.resize(batch);
            }
            if (frontier.empty()) {
                if (!booleanScreen()) return "infeasible";
                solveHigh(false);
                return feasibleHigh() ? "feasible" : "infeasible";
            }
            for (auto f : frontier) expand(f);
            std::vector<int32_t> touched(frontier.begin(), frontier.end());
            liftLow(touched);
            if (infeasibleLow()) return "infeasible";
            int64_t checkInterval =
                16 * (1 + int64_t(states.size()) / 1000000);
            if (rounds % checkInterval == 0 ||
                int64_t(states.size()) > exploreBudget) {
                if (booleanScreen()) {
                    ++checks;
                    bool cold = (checks % 8 == 0) ||
                                int64_t(states.size()) > exploreBudget;
                    solveHigh(true, cold);
                    if (feasibleHigh()) {
                        solveHigh(false, cold);
                        if (feasibleHigh()) return "feasible";
                    }
                }
                if (int64_t(states.size()) > exploreBudget) return "budget";
            }
            if (rounds % 64 == 0)
                std::fprintf(stderr, "progress rounds=%d explored=%zu\n",
                             rounds, states.size());
        }
    }

    void seed(const std::string& path) {
        std::ifstream in(path);
        std::string line;
        std::getline(in, line);  // header
        int seeded = 0;
        while (std::getline(in, line)) {
            std::stringstream row(line);
            std::string state, tokens, edges, marker;
            std::getline(row, state, '\t');
            std::getline(row, tokens, '\t');
            std::getline(row, edges, '\t');
            std::getline(row, marker, '\t');
            Case c;
            if (!parseCase(tokens + "|" + edges + "|" + marker, c)) continue;
            if (!canonicalize(c)) continue;
            int32_t index = intern(c);
            if (!states[index].explored && !states[index].sink) {
                expand(index);
                ++seeded;
            }
        }
        std::vector<int32_t> all;
        for (size_t i = 0; i < states.size(); ++i) all.push_back(int32_t(i));
        liftLow(all);
        std::fprintf(stderr, "seeded %d states\n", seeded);
    }

    void writeCertificate(const std::string& path) {
        // Emit the high-feasible policy closure in the standard format.
        std::ofstream out(path);
        out << "state\ttokens\tedges\tmarker\tcredit\taction\t"
               "outcome_index\ttarget\tdrop\tcost\ttag\n";
        std::vector<uint8_t> seen(states.size(), 0);
        std::deque<int32_t> queue{roots[0], roots[1]};
        auto caseColumns = [&](const Case& c) {
            std::string full = formatCase(c);
            size_t b1 = full.find('|');
            size_t b2 = full.find('|', b1 + 1);
            return std::array<std::string, 3>{full.substr(0, b1),
                                              full.substr(b1 + 1, b2 - b1 - 1),
                                              full.substr(b2 + 1)};
        };
        while (!queue.empty()) {
            int32_t index = queue.front();
            queue.pop_front();
            if (seen[index]) continue;
            seen[index] = 1;
            auto& s = states[index];
            auto cols = caseColumns(s.c);
            if (s.sink) {
                out << 's' << index << '\t' << cols[0] << '\t' << cols[1]
                    << '\t' << cols[2] << '\t'
                    << (wt.clean ? (s.high >> 7) : s.high)
                    << "\tterminal\t0\t-\t0\t0\t-\n";
                continue;
            }
            // pick the argmin action under high
            int bestAction = -1;
            int64_t bestReq = -1;
            for (size_t a = 0; a < s.actions.size(); ++a) {
                auto& [cost, edges] = s.actions[a];
                int64_t worst = 0;
                for (auto& [t, weight] : edges) {
                    int64_t v = states[t].high;
                    if (v > creditCap) {
                        worst = -1;
                        break;
                    }
                    worst = std::max(
                        worst, wt.clean
                                   ? cleanTransfer(cost < wt.scale, v, weight)
                                   : v - weight);
                }
                if (worst < 0 || worst > s.high) continue;
                if (bestAction < 0 || worst < bestReq) {
                    bestAction = int(a);
                    bestReq = worst;
                }
            }
            if (bestAction < 0) continue;
            const char* names[3] = {"flip", "observe", "forget"};
            auto& [cost, edges] = s.actions[bestAction];
            auto [kindTag, argument] = s.actionMeta[bestAction];
            for (size_t o = 0; o < edges.size(); ++o) {
                auto [t, weight] = edges[o];
                out << 's' << index << '\t' << cols[0] << '\t' << cols[1]
                    << '\t' << cols[2] << '\t'
                    << (wt.clean ? (s.high >> 7) : s.high) << '\t'
                    << names[kindTag] << ':' << int(argument) << '\t' << o
                    << "\ts" << t << '\t' << (weight + cost) << '\t' << cost
                    << "\tx\n";
                if (!seen[t]) queue.push_back(t);
            }
        }
    }
};

}  // namespace

namespace {

// Depth-limited adversarial local search: does the policy have a strategy of
// at most `flipsLeft` flips from this case whose accumulated weight is
// nonnegative against every outcome? Observations cost micro-units and do
// not consume flip depth; at most three consecutive observations between
// flips. Memoized per (case, flipsLeft, observeChain) within a node budget.
struct LocalProber {
    Weights wt;
    int tokenCap;
    int targetTokens = 0;  // discharge condition: end at or below this
    int64_t nodeBudget, nodes = 0;
    int64_t terminalNodeBudget = 10000, terminalNodes = 0;
    int64_t byteBudget = 2LL << 30, bytesUsed = 0;  // hard memory ceiling
    bool terminalEscape = false;
    enum class ObserveScope { All, Top, None } observeScope = ObserveScope::Top;
    struct Key {
        Case c;
        int flips;
        int chain;
        int merges;
        bool operator==(const Key& o) const {
            return flips == o.flips && chain == o.chain &&
                   merges == o.merges && c == o.c;
        }
    };
    struct KeyHash {
        size_t operator()(const Key& k) const {
            return CaseHash{}(k.c) * 1000003u + size_t(k.flips) * 8191u +
                   size_t(k.chain) * 31u + size_t(k.merges);
        }
    };
    struct Entry {
        int64_t proven = INT64_MIN;   // decide(need) true for need <= proven
        int64_t refuted = INT64_MAX;  // decide(need) false for need >= refuted
        bool inProgress = false;
    };
    struct ValueResult {
        int64_t lower;
        bool exact;
    };
    std::unordered_map<Key, Entry, KeyHash> memo;
    std::unordered_map<Key, int64_t, KeyHash> exactValueMemo;
    std::unordered_set<Key, KeyHash> valueInProgress;
    std::unordered_map<Key, int8_t, KeyHash> terminalMemo;
    std::unordered_set<Key, KeyHash> terminalInProgress;
    std::unordered_map<Case, std::vector<Action>, CaseHash> actionCache;
    int64_t maxDropPerFlip = 0;

    // The local probe can use all observations, only the top token's
    // endpoints, or none. Top remains the safe default for broad diagnostics;
    // attachment-specific probes can opt into the complete observation menu.
    void actionsFor(const Case& c, std::vector<Action>& out) {
        auto it = actionCache.find(c);
        if (it != actionCache.end()) { out = it->second; return; }
        auto actions = enumerateActions(c, wt, tokenCap);
        std::vector<Action> kept;
        for (auto& a : actions) {
            if (a.kindTag == 1) {
                if (observeScope == ObserveScope::None) continue;
                if (observeScope == ObserveScope::Top) {
                    int top1 = c.idA[0], top2 = c.idB[0];
                    if (a.argument != top1 && a.argument != top2) continue;
                }
            }
            kept.push_back(std::move(a));
        }
        std::sort(kept.begin(), kept.end(), [](const Action& x,
                                               const Action& y) {
            auto worstOf = [](const Action& a) {
                int64_t w = INT64_MAX;
                for (auto& o : a.outcomes) w = std::min(w, o.drop - a.cost);
                return w;
            };
            return worstOf(x) > worstOf(y);
        });
        // Cache only while under half the byte budget; past that, recompute
        // per visit: slower, memory-flat.
        int64_t entryBytes = sizeof(Case) + 256;
        for (auto& a : kept)
            entryBytes += sizeof(Action) + 128 +
                          int64_t(a.outcomes.size()) * (sizeof(Case) + 160);
        if (bytesUsed + entryBytes < byteBudget / 2) {
            bytesUsed += entryBytes;
            actionCache.emplace(c, kept);
        }
        out = std::move(kept);
    }

    // Can a terminating policy force a target-cycle sink within the remaining
    // horizon, regardless of accounting?  This exact side game preserves the
    // ordinary debt/merge pruning without discarding observation-revealed
    // terminal branches.
    int forceTerminal(const Case& c, int flipsLeft, int chain) {
        if (isSink(c)) return 1;
        if (++terminalNodes > terminalNodeBudget || bytesUsed > byteBudget)
            return -1;
        Key key{c, flipsLeft, chain, 0};
        auto known = terminalMemo.find(key);
        if (known != terminalMemo.end()) return known->second;
        if (terminalInProgress.contains(key)) return 0;
        terminalInProgress.insert(key);
        bool unknown = false;
        std::vector<Action> actions;
        actionsFor(c, actions);
        for (auto& a : actions) {
            bool isFlip = a.kindTag == 0;
            if (isFlip && flipsLeft == 0) continue;
            if (!isFlip && chain >= 3) continue;
            bool all = true;
            for (auto& o : a.outcomes) {
                int child = forceTerminal(o.c,
                                          flipsLeft - (isFlip ? 1 : 0),
                                          isFlip ? 0 : chain + 1);
                if (child == -1) unknown = true;
                if (child != 1) {
                    all = false;
                    break;
                }
            }
            if (all) {
                terminalInProgress.erase(key);
                terminalMemo.emplace(key, int8_t{1});
                return 1;
            }
        }
        terminalInProgress.erase(key);
        if (unknown) return -1;
        terminalMemo.emplace(key, int8_t{0});
        return 0;
    }

    // Decision form with branch-and-bound: can the policy guarantee
    // accumulated weight >= need after at least mergesLeft merge events,
    // within flipsLeft flips, against every outcome? Cycles fail (winning
    // strategies terminate); refutations cache only when budget-clean.
    // Returns 1 yes, 0 no, -1 budget-unknown.
    int decide(const Case& c, int flipsLeft, int chain, int mergesLeft,
               int64_t need) {
        if (mergesLeft <= 0 && need <= 0) return 1;
        if (isSink(c))
            return terminalEscape ? 1 : ((mergesLeft <= 0 && need <= 0) ? 1 : 0);
        bool accountingPrune = need > flipsLeft * maxDropPerFlip ||
                               mergesLeft > flipsLeft;
        if (accountingPrune) {
            if (terminalEscape) {
                int terminal = forceTerminal(c, flipsLeft, chain);
                if (terminal != 0) return terminal;
            }
            return 0;
        }
        if (++nodes > nodeBudget) return -1;
        if (bytesUsed > byteBudget) return -1;  // memory ceiling: stop clean
        Key key{c, flipsLeft, chain, mergesLeft};
        auto found = memo.find(key);
        if (found == memo.end())
            bytesUsed += sizeof(Key) + sizeof(Entry) + 128;  // + bucket/heap
        auto& entry = memo[key];
        if (need <= entry.proven) return 1;
        if (need >= entry.refuted) return 0;
        if (entry.inProgress) return 0;  // cycle: no terminating win here
        entry.inProgress = true;
        bool unknown = false;
        std::vector<Action> actions;
        actionsFor(c, actions);
        int result = 0;
        for (auto& a : actions) {
            bool isFlip = a.kindTag == 0;
            if (isFlip && flipsLeft == 0) continue;
            if (!isFlip && chain >= 3) continue;
            bool all = true;
            for (auto& o : a.outcomes) {
                bool merged = o.drop > 0;
                int sub = decide(o.c, flipsLeft - (isFlip ? 1 : 0),
                                 isFlip ? 0 : chain + 1,
                                 mergesLeft - (merged ? 1 : 0),
                                 need - (o.drop - a.cost));
                if (sub == -1) unknown = true;
                if (sub != 1) { all = false; break; }
            }
            if (all) { result = 1; break; }
        }
        auto& slot = memo[key];
        slot.inProgress = false;
        if (result == 1 && need > slot.proven) slot.proven = need;
        if (result == 0 && !unknown && need < slot.refuted) slot.refuted = need;
        return (result == 0 && unknown) ? -1 : result;
    }

    // Need-independent minimax.  The returned lower bound is achieved by a
    // terminating policy.  ``exact`` additionally says no action can do
    // better.  This collapses the many debt thresholds reached by decide()
    // into one value per finite-horizon state.
    ValueResult value(const Case& c, int flipsLeft, int chain, int mergesLeft) {
        static constexpr int64_t POS = INT64_MAX / 8;
        static constexpr int64_t NEG = INT64_MIN / 8;
        if (terminalEscape && isSink(c)) return {POS, true};
        if (++nodes > nodeBudget || bytesUsed > byteBudget) return {NEG, false};
        Key key{c, flipsLeft, chain, mergesLeft};
        auto known = exactValueMemo.find(key);
        if (known != exactValueMemo.end()) return {known->second, true};
        if (valueInProgress.contains(key)) return {NEG, true};
        valueInProgress.insert(key);

        int64_t best = mergesLeft <= 0 ? 0 : NEG;
        bool everyActionExact = true;
        std::vector<Action> actions;
        actionsFor(c, actions);
        for (auto& a : actions) {
            bool isFlip = a.kindTag == 0;
            if (isFlip && flipsLeft == 0) continue;
            if (!isFlip && chain >= 3) continue;
            int64_t worst = POS;
            bool hasExactWorst = false;
            bool allChildrenExact = true;
            for (auto& o : a.outcomes) {
                bool merged = o.drop > 0;
                auto child = value(o.c, flipsLeft - (isFlip ? 1 : 0),
                                   isFlip ? 0 : chain + 1,
                                   mergesLeft - (merged ? 1 : 0));
                int64_t gain = o.drop - a.cost;
                int64_t candidate;
                if (child.lower >= POS / 2) candidate = POS;
                else if (child.lower <= NEG / 2) candidate = NEG;
                else candidate = child.lower + gain;
                if (candidate < worst) {
                    worst = candidate;
                    hasExactWorst = child.exact;
                } else if (candidate == worst && child.exact) {
                    hasExactWorst = true;
                }
                allChildrenExact = allChildrenExact && child.exact;
            }
            bool actionExact = allChildrenExact || hasExactWorst;
            if (!actionExact) everyActionExact = false;
            if (worst > best) best = worst;
            if (best >= POS / 2) {
                everyActionExact = true;
                break;
            }
        }
        valueInProgress.erase(key);
        bool exact = everyActionExact;
        if (exact) exactValueMemo.emplace(key, best);
        return {best, exact};
    }

    bool winningAction(const Case& c, int flipsLeft, int chain,
                       int mergesLeft, int64_t need, Action& selected) {
        std::vector<Action> actions;
        actionsFor(c, actions);
        for (auto& a : actions) {
            bool isFlip = a.kindTag == 0;
            if (isFlip && flipsLeft == 0) continue;
            if (!isFlip && chain >= 3) continue;
            bool all = true;
            for (auto& o : a.outcomes) {
                bool merged = o.drop > 0;
                if (decide(o.c, flipsLeft - (isFlip ? 1 : 0),
                           isFlip ? 0 : chain + 1,
                           mergesLeft - (merged ? 1 : 0),
                           need - (o.drop - a.cost)) != 1) {
                    all = false;
                    break;
                }
            }
            if (all) {
                selected = a;
                return true;
            }
        }
        return false;
    }

    void emitStrategy(const Case& root, int flips, int merges, int64_t need) {
        struct Node {
            Case c;
            int flips, chain, merges;
            int64_t need;
        };
        auto keyOf = [](const Node& node) {
            return formatCase(node.c) + "|" + std::to_string(node.flips) +
                   "|" + std::to_string(node.chain) + "|" +
                   std::to_string(node.merges) + "|" +
                   std::to_string(node.need);
        };
        std::vector<Node> nodes;
        std::unordered_map<std::string, int> ids;
        auto internNode = [&](const Node& node) {
            std::string key = keyOf(node);
            auto found = ids.find(key);
            if (found != ids.end()) return found->second;
            int id = int(nodes.size());
            ids.emplace(std::move(key), id);
            nodes.push_back(node);
            return id;
        };
        internNode(Node{root, flips, 0, merges, need});
        for (size_t cursor = 0; cursor < nodes.size(); ++cursor) {
            if (nodes.size() > 10000)
                throw std::runtime_error("local strategy exceeds 10000 nodes");
            Node node = nodes[cursor];
            std::string text = formatCase(node.c);
            if (node.merges <= 0 && node.need <= 0) {
                std::printf("LOCAL_LEAF\t%zu\t%s\t%d\t%d\t%d\t%lld\n",
                            cursor, text.c_str(), node.flips, node.chain,
                            node.merges, (long long)node.need);
                continue;
            }
            if (terminalEscape && isSink(node.c)) {
                std::printf("LOCAL_TERMINAL\t%zu\t%s\t%d\t%d\t%d\t%lld\n",
                            cursor, text.c_str(), node.flips, node.chain,
                            node.merges, (long long)node.need);
                continue;
            }
            Action action;
            if (!winningAction(node.c, node.flips, node.chain, node.merges,
                               node.need, action))
                throw std::runtime_error("failed to reconstruct local strategy");
            const char* names[3] = {"flip", "observe", "forget"};
            std::printf("LOCAL_NODE\t%zu\t%s\t%d\t%d\t%d\t%lld\t%s:%d\n",
                        cursor, text.c_str(), node.flips, node.chain,
                        node.merges, (long long)node.need,
                        names[action.kindTag], int(action.argument));
            bool isFlip = action.kindTag == 0;
            for (size_t outcome = 0; outcome < action.outcomes.size(); ++outcome) {
                auto& o = action.outcomes[outcome];
                Node child{o.c,
                           node.flips - (isFlip ? 1 : 0),
                           isFlip ? 0 : node.chain + 1,
                           node.merges - (o.drop > 0 ? 1 : 0),
                           node.need - (o.drop - action.cost)};
                int target = internNode(child);
                std::printf("LOCAL_EDGE\t%zu\t%zu\t%d\t%lld\t%lld\n",
                            cursor, outcome, target, (long long)o.drop,
                            (long long)action.cost);
            }
        }
        std::printf("LOCAL_POLICY\t%zu\n", nodes.size());
    }
};

int runLocal(int argc, char** argv) {
    // local A B c cap flips nodeBudget discharge need|row casesFile
    //       [byteBudgetMB [observeScope]]
    Weights wt{};
    wt.singleton = std::atoll(argv[2]);
    wt.block = std::atoll(argv[3]);
    wt.flipCost = std::atoll(argv[4]);
    int cap = std::atoi(argv[5]);
    int flips = std::atoi(argv[6]);
    int64_t nodeBudget = std::atoll(argv[7]);
    int discharge = std::atoi(argv[8]);
    std::string needArgument = argv[9];
    bool rowNeed = needArgument == "row";
    int64_t fixedNeed = rowNeed ? 0 : std::atoll(argv[9]);
    int64_t byteBudgetMB = argc > 11 ? std::atoll(argv[11]) : 2048;
    std::string observeScope = argc > 12 ? argv[12] : "top";
    bool emitStrategy = false;
    bool terminalEscape = false;
    bool valueSearch = false;
    for (int index = 13; index < argc; ++index) {
        std::string option = argv[index];
        if (option == "emit") emitStrategy = true;
        else if (option == "terminal") terminalEscape = true;
        else if (option == "value") valueSearch = true;
        else throw std::runtime_error("local option must be emit, terminal, or value");
    }
    std::ifstream file;
    std::istream* input = &std::cin;
    if (std::string(argv[10]) != "-") {
        file.open(argv[10]);
        input = &file;
    }
    std::string line;
    std::getline(*input, line);
    while (std::getline(*input, line)) {
        std::stringstream row(line);
        std::string name, tokens, edges, marker, rowNeedText;
        std::getline(row, name, '\t');
        std::getline(row, tokens, '\t');
        std::getline(row, edges, '\t');
        std::getline(row, marker, '\t');
        std::getline(row, rowNeedText, '\t');
        int64_t need = fixedNeed;
        if (rowNeed) {
            if (rowNeedText.empty())
                throw std::runtime_error("row-local need is missing");
            need = std::stoll(rowNeedText);
        }
        Case c;
        if (!parseCase(tokens + "|" + edges + "|" + marker, c) || !canonicalize(c))
            continue;
        LocalProber prober{};
        prober.wt = wt;
        prober.tokenCap = cap;
        prober.nodeBudget = nodeBudget;
        prober.terminalNodeBudget = std::min<int64_t>(nodeBudget, 10000);
        prober.byteBudget = byteBudgetMB << 20;
        prober.terminalEscape = terminalEscape;
        if (observeScope == "none")
            prober.observeScope = LocalProber::ObserveScope::None;
        else if (observeScope == "top")
            prober.observeScope = LocalProber::ObserveScope::Top;
        else if (observeScope != "all")
            throw std::runtime_error("observe scope must be all, top, or none");
        prober.maxDropPerFlip =
            std::max({2 * wt.singleton - wt.block, wt.singleton, wt.block}) *
            wt.scale;
        int verdict;
        if (valueSearch) {
            auto result = prober.value(c, flips, 0, discharge);
            verdict = result.lower >= need ? 1 : (result.exact ? 0 : -1);
        } else {
            verdict = prober.decide(c, flips, 0, discharge, need);
        }
        const char* text = verdict == 1 ? "payable"
                                        : (verdict == 0 ? "deficit" : "unknown");
        std::printf("%s\t%s\t%lld\t%lld\n", name.c_str(), text,
                    (long long)need, (long long)prober.nodes);
        if (verdict == 1 && emitStrategy) {
            // Reconstruct with the threshold search after the value pass has
            // found a winning lower bound.  Keep the transition cache, but
            // give reconstruction its own full node budget.
            prober.nodes = 0;
            prober.memo.clear();
            prober.emitStrategy(c, flips, discharge, need);
        }
        std::fflush(stdout);
    }
    return 0;
}

int runProbe(int argc, char** argv) {
    // probe A B c cap creditFlips budget batch casesFile [clean] [si]
    Weights wt{};
    wt.singleton = std::atoll(argv[2]);
    wt.block = std::atoll(argv[3]);
    wt.flipCost = std::atoll(argv[4]);
    int cap = std::atoi(argv[5]);
    int64_t creditFlips = std::atoll(argv[6]);
    int64_t budget = std::atoll(argv[7]);
    int batch = std::atoi(argv[8]);
    bool useSI = false;
    for (int index = 10; index < argc; ++index) {
        std::string option = argv[index];
        if (option == "clean") wt.clean = true;
        else if (option == "si") useSI = true;
        else throw std::runtime_error("probe option must be clean or si");
    }
    std::ifstream in(argv[9]);
    std::string line;
    std::getline(in, line);  // header
    while (std::getline(in, line)) {
        std::stringstream row(line);
        std::string name, tokens, edges, marker;
        std::getline(row, name, '\t');
        std::getline(row, tokens, '\t');
        std::getline(row, edges, '\t');
        std::getline(row, marker, '\t');
        Case c;
        if (!parseCase(tokens + "|" + edges + "|" + marker, c) || !canonicalize(c))
            continue;
        LazySolver solver(wt, cap, creditFlips * wt.flipCharge());
        solver.roots[0] = solver.roots[1] = solver.intern(c);
        std::string verdict = useSI ? solver.runStrategyImprovement(budget, batch)
                                    : solver.run(budget, batch);
        std::printf("%s\t%s\t%zu\t%lld\n", name.c_str(), verdict.c_str(),
                    solver.states.size(),
                    (long long)solver.states[solver.roots[0]].high);
        std::fflush(stdout);
    }
    return 0;
}
}  // namespace

int main(int argc, char** argv) {
    if (argc >= 2 && std::string(argv[1]) == "xval") return runXval();
    if (argc >= 2 && std::string(argv[1]) == "probe" && argc >= 10)
        return runProbe(argc, argv);
    if (argc >= 2 && std::string(argv[1]) == "local" && argc >= 11)
        return runLocal(argc, argv);
    if (argc >= 2 && (std::string(argv[1]) == "lazy")) {
        if (argc < 8) {
            std::fprintf(stderr, "lazy A B c cap creditFlips budget batch [seed [cert]]\n");
            return 2;
        }
        Weights wt{};
        int effArgc = argc;
        bool useSI = false;
        if (effArgc > 2 && std::string(argv[effArgc - 1]) == "si") {
            useSI = true;
            --effArgc;
        }
        if (effArgc > 2 && std::string(argv[effArgc - 1]) == "clean") {
            wt.clean = true;
            --effArgc;
        }
        if (wt.clean && std::atoll(argv[4]) < 1) {
            std::fprintf(stderr, "clean mode requires flip cost >= 1\n");
            return 2;
        }
        wt.singleton = std::atoll(argv[2]);
        wt.block = std::atoll(argv[3]);
        wt.flipCost = std::atoll(argv[4]);
        int cap = std::atoi(argv[5]);
        int64_t creditFlips = std::atoll(argv[6]);
        int64_t budget = std::atoll(argv[7]);
        int batch = effArgc > 8 ? std::atoi(argv[8]) : 8192;
        LazySolver solver(wt, cap, creditFlips * wt.flipCharge());
        if (effArgc > 9 && std::string(argv[9]) != "-") {
            std::stringstream seedPaths(argv[9]);
            std::string seedPath;
            while (std::getline(seedPaths, seedPath, ','))
                if (!seedPath.empty()) solver.seed(seedPath);
        }
        std::string verdict = useSI ? solver.runStrategyImprovement(budget, batch)
                                    : solver.run(budget, batch);
        if (verdict == "feasible" && effArgc > 10)
            solver.writeCertificate(argv[10]);
        if (wt.clean)
            for (auto& s : solver.states) {
                s.high = s.high >> 7;
                s.low = s.low >> 7;
            }
        std::printf(
            "{\"verdict\": \"%s\", \"clean\": %s, \"ratio\": \"%lld/%lld\", \"block\": %lld, "
            "\"token_cap\": %d, \"explored_states\": %zu, "
            "\"root_high\": [%lld, %lld], \"root_low\": [%lld, %lld]}\n",
            verdict.c_str(), wt.clean ? "true" : "false",
            (long long)wt.singleton, (long long)wt.flipCost,
            (long long)wt.block, cap, solver.states.size(),
            (long long)solver.states[solver.roots[0]].high,
            (long long)solver.states[solver.roots[1]].high,
            (long long)solver.states[solver.roots[0]].low,
            (long long)solver.states[solver.roots[1]].low);
        return verdict == "feasible" ? 0 : 1;
    }
    std::fprintf(stderr, "modes: xval | lazy\n");
    return 2;
}
