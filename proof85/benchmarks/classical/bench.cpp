#include "methods.hpp"
#include "families.hpp"
#include "limits.hpp"
#include <chrono>
#include <array>
#include <iomanip>
#include <fstream>
#include <iostream>
#include <sstream>
#include <memory>
#include <stdexcept>
#include <tuple>
// Select the additional physical execution trial at build time. The
// solver-only executable has no array copying inside the timing loop.
#ifdef PANCAKE_EXECUTE
static constexpr bool execute = true;
#else
static constexpr bool execute = false;
#endif

// On macOS libstdc++ can report steady_clock in whole microseconds, which
// makes a short valid batch look like a zero. Use the monotonic uptime
// counter there. Never replace a zero measurement with an invented time.
#if defined(__APPLE__) && defined(__GLIBCXX__)
#include <time.h>
struct Clock {
    static std::chrono::nanoseconds now() {
        return std::chrono::nanoseconds(clock_gettime_nsec_np(CLOCK_UPTIME_RAW));
    }
};
#else
using Clock = std::chrono::steady_clock;
#endif
using Vec = std::vector<int>;
using Book = std::unique_ptr<pancake_book, decltype(&pancake_close)>;
using namespace std::chrono;
static uint64_t mix(uint64_t a, uint64_t b) {
    return (a ^ b) * 1099511628211ULL;
}
struct Stack {
    Vec p;
    std::array<Vec, MethodCount> gold;
    int source[MethodCount]{};
    Coverage coverage{};
    uint64_t hash;
    int gaps;
    explicit Stack(Vec &&x) : p(std::move(x)), hash(14695981039346656037ULL), gaps(0) {
        int n = int(p.size());
        for (int i = 0; i < n; ++i) {
            hash = mix(hash, p[i]);
            gaps += std::abs(p[i] - (i + 1 == n ? n : p[i + 1])) != 1;
        }
    }
};
static int run(const pancake_book *book, void *base, Method method, bool checked, const Vec &p,
               int *out, int *source) {
    if (method >= PriorSprint && method <= PriorShort)
        return prior(base, method - PriorSprint, checked, p.data(), int(p.size()), out, source);
    return method < Quick ? compare(method, checked, p.data(), int(p.size()), out)
                          : existing(book, method, checked, p.data(), int(p.size()), out, source);
}
static void require(bool b, const std::string &message, const Stack &s) {
    if (!b) {
        std::cerr << message << " n=" << s.p.size() << " key=" << std::hex << s.hash << std::dec
                  << " input";
        for (int i = 0; i < std::min(40, int(s.p.size())); ++i)
            std::cerr << " " << s.p[i];
        std::cerr << "\n";
        throw std::runtime_error(message);
    }
}
int main(int argc, char **argv) {
    if (argc != 5) {
        std::cerr << "bench <proof85/lean> <plan> <seed> <result-directory>\n";
        return 2;
    }
    std::ifstream plan(argv[2]);
    uint64_t seed = std::stoull(argv[3], nullptr, 0);
    std::string dir = argv[4];
    std::ofstream times(dir + "/times.csv"), words(dir + "/words.csv");
    if (!plan || !times || !words)
        return 2;
    times << "family,n,batch,samples,round,position,method,phase,elapsed_ns\n";
    words << "family,n,batch,item,hash,gaps";
    for (auto name : names)
        words << "," << name;
    words << ",quick_source,array_source,c_direct,c_paid,c_terminal,c_simple,c_table,c_other,c_"
             "refinement\n";
    std::unique_ptr<std::ofstream> moves, excluded;
    if constexpr (execute) {
        moves = std::make_unique<std::ofstream>(dir + "/moves.csv");
        *moves << "family,n,batch,item,hash,method,flips,total_length,swaps\n";
    }
    auto start = Clock::now();
    Book book(pancake_open(argv[1]), pancake_close);
    if (!book)
        throw std::runtime_error("opening proof data");
    std::cerr << "book_ns=" << duration_cast<nanoseconds>(Clock::now() - start).count()
              << " seed=" << seed << "\n";
    std::unique_ptr<void, decltype(&close_prior)> base(open_prior(argv[1]), close_prior);
    if (!base)
        throw std::runtime_error("opening original proof data");
    std::string line;
    while (std::getline(plan, line)) {
        if (line.empty() || line[0] == '#')
            continue;
        std::istringstream row(line);
        std::string family, methods, phases;
        int n, batches, samples, rounds;
        if (!(row >> family >> n >> batches >> samples >> rounds >> methods >> phases))
            throw std::runtime_error("plan");
        if (n < 2 || n > pancake::scale::scaleLimit || batches < 1 || samples < 1 || rounds < 1 ||
            ((family == "half" || family == "nearhalf" || family == "multiswap") &&
             (n < 8 || n % 4)))
            throw std::runtime_error("invalid stack plan");
        const std::string ids = "0123456789a";
        std::vector<Method> selected;
        std::vector<std::pair<Method, bool>> tasks;
        for (char key : methods) {
            auto id = ids.find(key);
            if (id >= MethodCount ||
                std::find(selected.begin(), selected.end(), Method(id)) != selected.end())
                throw std::runtime_error("method");
            selected.push_back(Method(id));
            for (char phase : phases) {
                if (execute ? phase != 'a' : (phase != 'c' && phase != 'u'))
                    throw std::runtime_error("phase");
                tasks.emplace_back(Method(id), phase != 'u');
            }
        }
        const bool covered = family == "covered";
        if (covered) {
            if (methods.find(ids[Chitturi]) == std::string::npos)
                throw std::runtime_error("covered plan needs the 2009 comparator");
            if (!excluded) {
                excluded = std::make_unique<std::ofstream>(dir + "/excluded.csv");
                *excluded << "family,n,batch,item,hash,c_refinement\n";
            }
        }
        int stride = 2 * n + 32;
        if (samples > 100000000 / stride)
            throw std::runtime_error("batch size");
        Vec output(stride * samples), counts(samples), src(samples);
        Vec scratch;
        if constexpr (execute)
            scratch.resize(n * samples);
        for (int batch = 0; batch < batches; ++batch) {
            uint64_t tag = mix(mix(seed, n), batch);
            for (unsigned char c : family)
                tag = mix(tag, c);
            gen::Generator rng(tag);
            std::vector<Stack> stacks;
            stacks.reserve(samples);
            for (int i = 0; i < samples; ++i) {
                // Sensitivity trial. Decide eligibility from the scalar model
                // before timing. No timings or performance comparisons are used
                // to choose examples. Record every excluded draw for replay.
                for (int attempt = 0;; ++attempt) {
                    if (attempt >= 128)
                        throw std::runtime_error("covered draw limit");
                    stacks.emplace_back(rng.make(covered ? "uniform" : family, n));
                    if (!covered)
                        break;
                    auto &candidate = stacks.back();
                    auto c = auditC(candidate.p.data(), n, output.data());
                    require(c.length >= 0, "selection audit failure", candidate);
                    if (!c.refinement)
                        break;
                    *excluded << family << "," << n << "," << batch << "," << i << "," << std::hex
                              << candidate.hash << std::dec << "," << c.refinement << "\n";
                    stacks.pop_back();
                }
                Stack &s = stacks.back();
                require(checkedPrefix(s.p.data(), n) >= 0, "bad permutation", s);
                for (Method m : selected) {
                    int k = run(book.get(), base.get(), m, true, s.p, output.data(), s.source + m);
                    require(k >= 0 && k < stride,
                            std::string("miss/error ") + names[m] + " " + std::to_string(k), s);
                    bool ok = n <= 4096 ? pancake_check(s.p.data(), n, output.data(), k)
                                        : pancake_scale_check(s.p.data(), n, output.data(), k);
                    require(ok, "independent replay", s);
                    if (m >= Quick)
                        require(k <= pancake::scale::cap(n), "solver cap", s);
                    if (m == GP || m == DirectGP)
                        require(3 * k <= 5 * n + 5, "1979 bound", s);
                    if (m == Chitturi)
                        require(11 * k <= 18 * n + 22, "18/11 accounting", s);
                    s.gold[m].assign(output.begin(), output.begin() + k);
                    if constexpr (execute) {
                        int64_t length = 0, swaps = 0;
                        for (int cut : s.gold[m]) {
                            length += cut;
                            swaps += cut / 2;
                        }
                        *moves << family << "," << n << "," << batch << "," << i << "," << std::hex
                               << s.hash << std::dec << "," << names[m] << "," << k << "," << length
                               << "," << swaps << "\n";
                    }
                    if (m == GP || m == DirectGP) {
                        int length = auditG(s.p.data(), n, output.data(), m == DirectGP);
                        require(length == k &&
                                    std::equal(s.gold[m].begin(), s.gold[m].end(), output.begin()),
                                "1979 audit disagreement", s);
                    }
                    if (m == Chitturi) {
                        auto c = auditC(s.p.data(), n, output.data());
                        require(c.length == k &&
                                    std::equal(s.gold[m].begin(), s.gold[m].end(), output.begin()),
                                "2009 audit disagreement", s);
                        require(!covered || !c.refinement, "covered stack used refinement", s);
                        s.coverage = c;
                    }
                }
                for (int m = Sprint; m <= Short; ++m) {
                    if (methods.find(ids[m]) != std::string::npos &&
                        methods.find(ids[m + 3]) != std::string::npos)
                        require(s.gold[m] == s.gold[m + 3], "existing method changed", s);
                }
                auto c = s.coverage;
                words << family << "," << n << "," << batch << "," << i << "," << std::hex << s.hash
                      << std::dec << "," << s.gaps;
                for (int m = 0; m < MethodCount; ++m) {
                    words << ",";
                    if (methods.find(ids[m]) != std::string::npos)
                        words << s.gold[m].size();
                }
                words << "," << s.source[Quick] << "," << s.source[ArrayPolicy] << "," << c.direct
                      << "," << c.paid << "," << c.terminal << "," << c.simple << "," << c.exact
                      << "," << c.other << "," << c.refinement << "\n";
            }
            // Warm caches using every complete checked solver during preflight.
            // Rotate a shuffled order so every method gets each time slot
            // once per complete cycle. Output checks stay outside the timer.
            gen::Generator order(tag ^ 0xab798032138aULL);
            for (int r = 0; r < rounds; ++r) {
                if (r % int(tasks.size()) == 0)
                    order.shuffle(tasks);
                for (int slot = 0; slot < int(tasks.size()); ++slot) {
                    auto [method, checked] = tasks[(slot + r) % tasks.size()];
                    if constexpr (execute) {
                        for (int i = 0; i < samples; ++i)
                            std::copy(stacks[i].p.begin(), stacks[i].p.end(),
                                      scratch.begin() + n * i);
                    }
                    auto a = Clock::now();
                    for (int i = 0; i < samples; ++i) {
                        int *w = output.data() + stride * i;
                        counts[i] = run(book.get(), base.get(), method, checked, stacks[i].p, w,
                                        src.data() + i);
                        if constexpr (execute) {
                            if (counts[i] < 0 || counts[i] >= stride)
                                throw std::runtime_error("invalid word size");
                            int *p = scratch.data() + n * i;
                            for (int j = 0; j < counts[i]; ++j) {
                                if (w[j] < 2 || w[j] > n)
                                    throw std::runtime_error("invalid cut");
                                std::reverse(p, p + w[j]);
                            }
                        }
                    }
                    auto elapsed = duration_cast<nanoseconds>(Clock::now() - a).count();
                    for (int i = 0; i < samples; ++i) {
                        auto &s = stacks[i];
                        auto &gold = s.gold[method];
                        if constexpr (execute) {
                            int *p = scratch.data() + n * i;
                            require(std::is_sorted(p, p + n), "unsorted working array", s);
                        }
                        require(
                            counts[i] == int(gold.size()) &&
                                std::equal(gold.begin(), gold.end(), output.begin() + stride * i),
                            "output changed between checks", s);
                    }
                    times << family << "," << n << "," << batch << "," << samples << "," << r << ","
                          << slot << "," << names[method] << ","
                          << (execute   ? "apply"
                              : checked ? "checked"
                                        : "core")
                          << "," << elapsed << "\n";
                }
            }
        }
        words.flush();
        times.flush();
        std::cerr << family << " " << n << " " << batches * samples << " ok cumulative_s="
                  << duration_cast<milliseconds>(Clock::now() - start).count() * .001 << "\n";
    }
    if (!words || !times || (moves && !moves->flush()) || (excluded && !excluded->flush()))
        throw std::runtime_error("write error");
}
