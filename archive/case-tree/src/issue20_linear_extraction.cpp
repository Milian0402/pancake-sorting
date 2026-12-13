// Exact signed-atom obstruction to the proposed interior domino extraction.
//
// There are k marked target-consecutive atoms and one opaque spectator atom.
// Prefix signed reversals may move and reverse the spectator but may not cut it.
// A goal has the k marked atoms physically consecutive as one linear target
// run, in either orientation. This is the correct local model for an interior
// target interval. It deliberately does not give the marked interval a false
// cyclic wrap adjacency.
//
// Build:
//   c++ -std=c++20 -O3 -Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror
//       src/issue20_linear_extraction.cpp -o issue20_linear_extraction
// Run:
//   ./issue20_linear_extraction 5
//   ./issue20_linear_extraction 6
//   ./issue20_linear_extraction 7

#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>

namespace {

std::uint64_t factorial[11]{};

std::uint64_t rank_permutation(const std::vector<int>& permutation) {
    std::uint64_t rank = 0;
    const int size = static_cast<int>(permutation.size());
    for (int index = 0; index < size; ++index) {
        int smaller = 0;
        for (int later = index + 1; later < size; ++later) {
            smaller += permutation[static_cast<std::size_t>(later)] <
                       permutation[static_cast<std::size_t>(index)];
        }
        rank = rank * static_cast<std::uint64_t>(size - index) +
               static_cast<std::uint64_t>(smaller);
    }
    return rank;
}

void unrank_permutation(
    std::uint64_t rank,
    int size,
    std::vector<int>& permutation) {
    std::vector<int> available(static_cast<std::size_t>(size));
    for (int value = 0; value < size; ++value) {
        available[static_cast<std::size_t>(value)] = value;
    }
    permutation.resize(static_cast<std::size_t>(size));
    for (int index = 0; index < size; ++index) {
        const auto place = factorial[size - 1 - index];
        const int digit = static_cast<int>(rank / place);
        rank %= place;
        permutation[static_cast<std::size_t>(index)] =
            available[static_cast<std::size_t>(digit)];
        available.erase(available.begin() + digit);
    }
}

std::uint64_t encode(
    const std::vector<int>& permutation,
    std::uint32_t signs) {
    return (rank_permutation(permutation) << permutation.size()) | signs;
}

void decode(
    std::uint64_t identifier,
    int size,
    std::vector<int>& permutation,
    std::uint32_t& signs) {
    const auto sign_mask = (std::uint64_t{1} << size) - 1U;
    signs = static_cast<std::uint32_t>(identifier & sign_mask);
    unrank_permutation(identifier >> size, size, permutation);
}

std::uint64_t prefix_flip(
    std::uint64_t identifier,
    int size,
    int length) {
    std::vector<int> permutation;
    std::uint32_t signs = 0;
    decode(identifier, size, permutation, signs);
    std::reverse(permutation.begin(), permutation.begin() + length);

    std::uint32_t reversed_signs = 0;
    for (int index = 0; index < length; ++index) {
        const auto bit = static_cast<std::uint32_t>(
            ((signs >> index) & 1U) ^ 1U);
        reversed_signs |= bit << (length - 1 - index);
    }
    const auto prefix_mask =
        static_cast<std::uint32_t>((std::uint64_t{1} << length) - 1U);
    signs = (signs & ~prefix_mask) | reversed_signs;
    return encode(permutation, signs);
}

bool is_goal(std::uint64_t identifier, int selected) {
    const int size = selected + 1;
    std::vector<int> permutation;
    std::uint32_t signs = 0;
    decode(identifier, size, permutation, signs);

    int first = size;
    int last = -1;
    for (int index = 0; index < size; ++index) {
        if (permutation[static_cast<std::size_t>(index)] < selected) {
            first = std::min(first, index);
            last = std::max(last, index);
        }
    }
    if (last - first + 1 != selected) {
        return false;
    }

    bool forward = true;
    bool reverse = true;
    for (int offset = 0; offset < selected; ++offset) {
        const int position = first + offset;
        const bool negative = ((signs >> position) & 1U) != 0;
        const int label = permutation[static_cast<std::size_t>(position)];
        forward = forward && !negative && label == offset;
        reverse = reverse && negative && label == selected - 1 - offset;
    }
    return forward || reverse;
}

struct Result {
    int selected = 0;
    std::uint64_t states = 0;
    std::uint64_t goals = 0;
    int maximum_distance = 0;
    std::uint64_t maximum_states = 0;
    std::vector<int> witness;
    std::vector<int> path;
};

Result solve(int selected) {
    if (selected < 2 || selected > 7) {
        throw std::runtime_error("supported range: 2 <= selected <= 7");
    }
    const int size = selected + 1;
    factorial[0] = 1;
    for (int value = 1; value <= 10; ++value) {
        factorial[value] =
            factorial[value - 1] * static_cast<std::uint64_t>(value);
    }
    const auto state_count = factorial[size] * (std::uint64_t{1} << size);
    constexpr auto unseen = std::numeric_limits<std::uint8_t>::max();
    std::vector<std::uint8_t> distance(
        static_cast<std::size_t>(state_count), unseen);
    std::vector<std::uint32_t> queue;
    queue.reserve(static_cast<std::size_t>(state_count));

    std::uint64_t goal_count = 0;
    for (std::uint64_t identifier = 0;
         identifier < state_count;
         ++identifier) {
        if (is_goal(identifier, selected)) {
            distance[static_cast<std::size_t>(identifier)] = 0;
            queue.push_back(static_cast<std::uint32_t>(identifier));
            ++goal_count;
        }
    }

    std::size_t head = 0;
    while (head < queue.size()) {
        const auto identifier = queue[head++];
        const auto next_distance = static_cast<std::uint8_t>(
            distance[static_cast<std::size_t>(identifier)] + 1U);
        for (int length = 1; length <= size; ++length) {
            const auto successor = prefix_flip(identifier, size, length);
            auto& value = distance[static_cast<std::size_t>(successor)];
            if (value == unseen) {
                value = next_distance;
                queue.push_back(static_cast<std::uint32_t>(successor));
            }
        }
    }
    if (queue.size() != state_count) {
        throw std::runtime_error("signed prefix graph is disconnected");
    }

    int maximum = 0;
    std::uint64_t maximum_count = 0;
    std::uint64_t witness_id = 0;
    for (std::uint64_t identifier = 0;
         identifier < state_count;
         ++identifier) {
        const int value = distance[static_cast<std::size_t>(identifier)];
        if (value > maximum) {
            maximum = value;
            maximum_count = 1;
            witness_id = identifier;
        } else if (value == maximum) {
            ++maximum_count;
        }
    }

    std::vector<int> permutation;
    std::uint32_t signs = 0;
    decode(witness_id, size, permutation, signs);
    std::vector<int> witness;
    witness.reserve(static_cast<std::size_t>(size));
    for (int index = 0; index < size; ++index) {
        const int label = permutation[static_cast<std::size_t>(index)] + 1;
        witness.push_back(((signs >> index) & 1U) != 0 ? -label : label);
    }

    std::vector<int> path;
    auto current = witness_id;
    while (distance[static_cast<std::size_t>(current)] > 0) {
        bool found = false;
        for (int length = 1; length <= size; ++length) {
            const auto successor = prefix_flip(current, size, length);
            if (static_cast<unsigned>(
                    distance[static_cast<std::size_t>(successor)]) + 1U ==
                static_cast<unsigned>(
                    distance[static_cast<std::size_t>(current)])) {
                path.push_back(length);
                current = successor;
                found = true;
                break;
            }
        }
        if (!found) {
            throw std::runtime_error("shortest path reconstruction failed");
        }
    }

    return Result{
        selected,
        state_count,
        goal_count,
        maximum,
        maximum_count,
        std::move(witness),
        std::move(path),
    };
}

void print_vector(const std::vector<int>& values) {
    for (std::size_t index = 0; index < values.size(); ++index) {
        if (index != 0) {
            std::cout << ',';
        }
        std::cout << values[index];
    }
}

}  // namespace

int main(int argc, char** argv) {
    try {
        const int selected = argc == 2 ? std::stoi(argv[1]) : 5;
        const auto result = solve(selected);
        std::cout << "selected\tstates\tgoals\tmax_distance\tmax_states\twitness\tpath\n";
        std::cout << result.selected << '\t' << result.states << '\t'
                  << result.goals << '\t' << result.maximum_distance << '\t'
                  << result.maximum_states << '\t';
        print_vector(result.witness);
        std::cout << '\t';
        print_vector(result.path);
        std::cout << '\n';
        return 0;
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 2;
    }
}
