// Exact obstruction to a phase-separated two-pair discharge.
//
// Build:
//   c++ -O3 -std=c++17 src/check_two_pair_phase_split.cpp -o /tmp/check-p2
// Run:
//   /tmp/check-p2
//
// The legal graph is directed: a prefix reversal is allowed only when its cut
// does not split a block core in the source state.  Backward searches therefore
// generate a predecessor by applying the involutive flip and test legality in
// that predecessor.

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

namespace {

constexpr int N = 10;
using Permutation = std::array<std::uint8_t, N>;

std::array<std::uint32_t, N + 1> make_factorials() {
    std::array<std::uint32_t, N + 1> result{};
    result[0] = 1;
    for (int i = 1; i <= N; ++i) {
        result[i] = result[i - 1] * static_cast<std::uint32_t>(i);
    }
    return result;
}

const auto FACTORIAL = make_factorials();
constexpr std::uint8_t UNSEEN = std::numeric_limits<std::uint8_t>::max();

int select_kth(std::uint16_t mask, int index) {
    for (int value = 0; value < N; ++value) {
        if ((mask & (std::uint16_t{1} << value)) == 0) {
            continue;
        }
        if (index == 0) {
            return value;
        }
        --index;
    }
    std::abort();
}

void unrank_permutation(std::uint32_t rank, Permutation& permutation) {
    std::uint16_t unused = (std::uint16_t{1} << N) - 1;
    for (int position = 0; position < N; ++position) {
        const std::uint32_t place = FACTORIAL[N - 1 - position];
        const int digit = static_cast<int>(rank / place);
        rank %= place;
        const int value = select_kth(unused, digit);
        permutation[position] = static_cast<std::uint8_t>(value);
        unused &= static_cast<std::uint16_t>(~(std::uint16_t{1} << value));
    }
}

std::uint32_t rank_permutation(const Permutation& permutation) {
    std::uint16_t unused = (std::uint16_t{1} << N) - 1;
    std::uint32_t rank = 0;
    for (int position = 0; position < N; ++position) {
        const int value = permutation[position];
        const std::uint16_t below = unused & ((std::uint16_t{1} << value) - 1);
        const int digit = __builtin_popcount(static_cast<unsigned>(below));
        rank += static_cast<std::uint32_t>(digit) * FACTORIAL[N - 1 - position];
        unused &= static_cast<std::uint16_t>(~(std::uint16_t{1} << value));
    }
    return rank;
}

bool target_adjacent(int left, int right) {
    const int difference = (left - right + N) % N;
    return difference == 1 || difference == N - 1;
}

struct Decomposition {
    std::uint8_t singletons = 0;
    std::uint8_t blocks = 0;
    std::uint16_t forbidden_cuts = 0;
    bool top_block = false;
};

Decomposition decompose(const Permutation& permutation) {
    Decomposition result;
    int lo = 0;
    while (lo < N) {
        int hi = lo + 1;
        while (
            hi < N &&
            target_adjacent(permutation[hi - 1], permutation[hi])
        ) {
            ++hi;
        }

        std::uint16_t run_values = 0;
        for (int position = lo; position < hi; ++position) {
            run_values |= std::uint16_t{1} << permutation[position];
        }

        int first_marked = -1;
        int last_marked = -1;
        bool gap_after_marked = false;
        for (int position = lo; position < hi; ++position) {
            const int mate = permutation[position] ^ 1;
            const bool marked = (run_values & (std::uint16_t{1} << mate)) != 0;
            if (marked) {
                if (gap_after_marked) {
                    throw std::logic_error("non-contiguous block core");
                }
                if (first_marked < 0) {
                    first_marked = position;
                }
                last_marked = position;
            } else if (first_marked >= 0) {
                gap_after_marked = true;
            }
        }

        if (first_marked < 0) {
            result.singletons += static_cast<std::uint8_t>(hi - lo);
        } else {
            if (last_marked <= first_marked) {
                throw std::logic_error("block core of size one");
            }
            result.singletons += static_cast<std::uint8_t>(
                (first_marked - lo) + (hi - 1 - last_marked)
            );
            ++result.blocks;
            if (first_marked == 0) {
                result.top_block = true;
            }
            for (int cut = first_marked + 1; cut <= last_marked; ++cut) {
                result.forbidden_cuts |= std::uint16_t{1} << cut;
            }
        }
        lo = hi;
    }
    return result;
}

void prefix_reverse(Permutation& permutation, int cut) {
    std::reverse(permutation.begin(), permutation.begin() + cut);
}

bool legal_cut(const Decomposition& decomposition, int cut) {
    return (decomposition.forbidden_cuts & (std::uint16_t{1} << cut)) == 0;
}

template <typename GoalPredicate>
std::vector<std::uint8_t> backward_ball(
    const std::vector<Decomposition>& metadata,
    int maximum_depth,
    GoalPredicate goal
) {
    const std::uint32_t total = FACTORIAL[N];
    std::vector<std::uint8_t> distance(total, UNSEEN);
    std::vector<std::uint32_t> queue;
    queue.reserve(total);

    for (std::uint32_t rank = 0; rank < total; ++rank) {
        if (goal(metadata[rank])) {
            distance[rank] = 0;
            queue.push_back(rank);
        }
    }

    Permutation target{};
    std::size_t head = 0;
    while (head < queue.size()) {
        const std::uint32_t target_rank = queue[head++];
        const int target_distance = distance[target_rank];
        if (maximum_depth >= 0 && target_distance >= maximum_depth) {
            continue;
        }
        unrank_permutation(target_rank, target);

        for (int cut = 2; cut <= N; ++cut) {
            prefix_reverse(target, cut);
            const std::uint32_t predecessor_rank = rank_permutation(target);
            prefix_reverse(target, cut);
            if (distance[predecessor_rank] != UNSEEN) {
                continue;
            }
            if (!legal_cut(metadata[predecessor_rank], cut)) {
                continue;
            }
            distance[predecessor_rank] = static_cast<std::uint8_t>(
                target_distance + 1
            );
            queue.push_back(predecessor_rank);
        }
    }
    return distance;
}

std::vector<std::uint8_t> exact_terminal_distances(
    const std::vector<Decomposition>& metadata
) {
    const std::uint32_t total = FACTORIAL[N];
    std::vector<std::uint8_t> distance(total, UNSEEN);
    std::vector<std::uint32_t> queue;
    queue.reserve(total);

    Permutation terminal{};
    for (int shift = 0; shift < N; ++shift) {
        for (int position = 0; position < N; ++position) {
            terminal[position] = static_cast<std::uint8_t>((shift + position) % N);
        }
        for (int direction = 0; direction < 2; ++direction) {
            if (direction == 1) {
                std::reverse(terminal.begin(), terminal.end());
            }
            const std::uint32_t rank = rank_permutation(terminal);
            if (distance[rank] == UNSEEN) {
                distance[rank] = 0;
                queue.push_back(rank);
            }
            if (direction == 1) {
                std::reverse(terminal.begin(), terminal.end());
            }
        }
    }

    Permutation target{};
    std::size_t head = 0;
    while (head < queue.size()) {
        const std::uint32_t target_rank = queue[head++];
        const int target_distance = distance[target_rank];
        unrank_permutation(target_rank, target);
        for (int cut = 2; cut <= N; ++cut) {
            prefix_reverse(target, cut);
            const std::uint32_t predecessor_rank = rank_permutation(target);
            prefix_reverse(target, cut);
            if (distance[predecessor_rank] != UNSEEN) {
                continue;
            }
            if (!legal_cut(metadata[predecessor_rank], cut)) {
                continue;
            }
            distance[predecessor_rank] = static_cast<std::uint8_t>(
                target_distance + 1
            );
            queue.push_back(predecessor_rank);
        }
    }
    return distance;
}

void print_permutation(const Permutation& permutation) {
    for (int position = 0; position < N; ++position) {
        if (position != 0) {
            std::cout << ' ';
        }
        std::cout << static_cast<int>(permutation[position]);
    }
}

}  // namespace

int main() {
    const std::uint32_t total = FACTORIAL[N];
    std::vector<Decomposition> metadata(total);
    Permutation permutation{};
    for (std::uint32_t rank = 0; rank < total; ++rank) {
        unrank_permutation(rank, permutation);
        metadata[rank] = decompose(permutation);
    }

    // Phase A: finish both pairs before doing the all-block phase, in <=3.
    const auto all_block_in_three = backward_ball(
        metadata,
        3,
        [](const Decomposition& decomposition) {
            return decomposition.singletons == 0;
        }
    );

    // Phase B: spend one extra flip, but require one pair to have been
    // absorbed into an existing block, so B <= q+1 = 4 for q=3.
    const auto absorbed_in_four = backward_ball(
        metadata,
        4,
        [](const Decomposition& decomposition) {
            return decomposition.singletons == 0 && decomposition.blocks <= 4;
        }
    );

    std::uint64_t failures = 0;
    for (std::uint32_t rank = 0; rank < total; ++rank) {
        const auto& decomposition = metadata[rank];
        if (
            decomposition.singletons == 4 &&
            decomposition.blocks == 3 &&
            decomposition.top_block &&
            all_block_in_three[rank] == UNSEEN &&
            absorbed_in_four[rank] == UNSEEN
        ) {
            ++failures;
        }
    }
    if (failures != 300) {
        std::cerr << "expected 300 phase-separation failures, found "
                  << failures << '\n';
        return 1;
    }

    const Permutation witness = {0, 1, 3, 5, 4, 2, 6, 8, 9, 7};
    const std::uint32_t witness_rank = rank_permutation(witness);
    const auto& witness_decomposition = metadata[witness_rank];
    if (
        witness_decomposition.singletons != 4 ||
        witness_decomposition.blocks != 3 ||
        !witness_decomposition.top_block ||
        all_block_in_three[witness_rank] != UNSEEN ||
        absorbed_in_four[witness_rank] != UNSEEN
    ) {
        std::cerr << "the named witness does not certify the intended failure\n";
        return 1;
    }

    const auto exact_distance = exact_terminal_distances(metadata);
    if (exact_distance[witness_rank] != 8) {
        std::cerr << "expected exact no-split distance 8, found "
                  << static_cast<int>(exact_distance[witness_rank]) << '\n';
        return 1;
    }

    const std::array<int, 8> certificate = {2, 5, 2, 6, 3, 7, 9, 2};
    permutation = witness;
    for (const int cut : certificate) {
        const auto decomposition = decompose(permutation);
        if (!legal_cut(decomposition, cut)) {
            std::cerr << "certificate splits a block at cut " << cut << '\n';
            return 1;
        }
        prefix_reverse(permutation, cut);
    }
    if (exact_distance[rank_permutation(permutation)] != 0) {
        std::cerr << "certificate did not end at a cyclic terminal\n";
        return 1;
    }

    std::cout << "PASS: 300 q=3,p=2 states refute the phase-separated reduction\n";
    std::cout << "witness: ";
    print_permutation(witness);
    std::cout << "\nexact no-split distance: 8\ncertificate cuts: ";
    for (std::size_t i = 0; i < certificate.size(); ++i) {
        if (i != 0) {
            std::cout << ' ';
        }
        std::cout << certificate[i];
    }
    std::cout << '\n';
    return 0;
}
