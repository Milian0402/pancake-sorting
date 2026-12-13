/* Exact finite audit of Hunter's paired cyclic potential for prefix reversals.
 *
 * This replaces the retired linear-run/identity experiment. Hunter's model is:
 *   - target adjacency is cyclic (0 and n-1 are adjacent);
 *   - partners are (0,1), (2,3), ...;
 *   - a value is free iff its partner is outside its maximal cyclic-adjacency
 *     run; all partner-covered values in one such run form one Hunter block;
 *   - the target set is every one-run cyclic permutation, not only identity.
 *
 * For every even n <= 10, multi-source BFS computes the exact prefix distance
 * D to that target set and audits
 *
 *     gap2 = 2D - (3S + 4B) = 2(D - nu).
 *
 * It also studies the nonterminal frontier gap2=-6. "setup_only" means every
 * distance-decreasing first move has zero Hunter-potential drop. The macro
 * columns give the shortest prefix of an optimal path whose potential drop
 * pays its number of flips, in doubled units.
 *
 * Finite evidence only. It does not prove an arbitrary-n strategy.
 *
 * Build: cc -O3 -std=c11 src/exhaust_potential_gap.c -o exhaust_potential_gap
 * Run:   ./exhaust_potential_gap 10
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX_N 10
#define UNSEEN 255u

static uint32_t fact[MAX_N + 1];

typedef struct {
    uint8_t value[MAX_N];
} Perm;

typedef struct {
    int singletons;
    int blocks;
} Counts;

static void init_fact(void) {
    fact[0] = 1;
    for (int i = 1; i <= MAX_N; ++i) fact[i] = fact[i - 1] * (uint32_t)i;
}

static int select_kth(uint16_t mask, int k) {
    for (int value = 0; value < MAX_N; ++value) {
        if ((mask & (uint16_t)(1u << value)) == 0) continue;
        if (k-- == 0) return value;
    }
    abort();
}

static void unrank_perm(uint32_t rank, int n, Perm *perm) {
    uint16_t unused = (uint16_t)((1u << n) - 1u);
    for (int i = 0; i < n; ++i) {
        uint32_t place = fact[n - 1 - i];
        int digit = (int)(rank / place);
        rank %= place;
        int value = select_kth(unused, digit);
        perm->value[i] = (uint8_t)value;
        unused = (uint16_t)(unused & ~(uint16_t)(1u << value));
    }
}

static uint32_t rank_perm(const Perm *perm, int n) {
    uint16_t unused = (uint16_t)((1u << n) - 1u);
    uint32_t rank = 0;
    for (int i = 0; i < n; ++i) {
        int value = perm->value[i];
        uint16_t below = (uint16_t)(unused & (uint16_t)((1u << value) - 1u));
        int digit = __builtin_popcount((unsigned)below);
        rank += (uint32_t)digit * fact[n - 1 - i];
        unused = (uint16_t)(unused & ~(uint16_t)(1u << value));
    }
    return rank;
}

static void prefix_reverse(Perm *perm, int cut) {
    for (int left = 0, right = cut - 1; left < right; ++left, --right) {
        uint8_t tmp = perm->value[left];
        perm->value[left] = perm->value[right];
        perm->value[right] = tmp;
    }
}

static int target_adjacent(int left, int right, int n) {
    int difference = (left - right + n) % n;
    return difference == 1 || difference == n - 1;
}

static Counts hunter_counts(const Perm *perm, int n) {
    int position[MAX_N];
    int run_id[MAX_N];
    int run = 0;
    for (int i = 0; i < n; ++i) position[perm->value[i]] = i;
    run_id[0] = 0;
    for (int i = 1; i < n; ++i) {
        if (!target_adjacent(perm->value[i - 1], perm->value[i], n)) ++run;
        run_id[i] = run;
    }

    uint16_t block_runs = 0;
    Counts counts = {0, 0};
    for (int value = 0; value < n; ++value) {
        int partner = value ^ 1;
        int value_run = run_id[position[value]];
        int partner_run = run_id[position[partner]];
        if (value_run != partner_run) {
            ++counts.singletons;
        } else if ((block_runs & (uint16_t)(1u << value_run)) == 0) {
            block_runs = (uint16_t)(block_runs | (uint16_t)(1u << value_run));
            ++counts.blocks;
        }
    }
    return counts;
}

static int nu2(const Perm *perm, int n) {
    Counts counts = hunter_counts(perm, n);
    return 3 * counts.singletons + 4 * counts.blocks;
}

static uint32_t seed_terminals(int n, uint8_t *distance, uint32_t *queue) {
    Perm perm;
    uint32_t tail = 0;
    for (int shift = 0; shift < n; ++shift) {
        for (int i = 0; i < n; ++i) perm.value[i] = (uint8_t)((shift + i) % n);
        for (int orientation = 0; orientation < 2; ++orientation) {
            if (orientation) prefix_reverse(&perm, n);
            uint32_t rank = rank_perm(&perm, n);
            if (distance[rank] == UNSEEN) {
                distance[rank] = 0;
                queue[tail++] = rank;
            }
            if (orientation) prefix_reverse(&perm, n);
        }
    }
    return tail;
}

static int shortest_paying_optimal_macro(
    uint32_t start,
    int n,
    const uint8_t *distance,
    uint32_t total_states,
    uint32_t *current,
    uint32_t *next,
    uint32_t *seen_stamp,
    uint32_t stamp
) {
    Perm perm;
    unrank_perm(start, n, &perm);
    int start_nu2 = nu2(&perm, n);
    uint32_t current_count = 1;
    current[0] = start;
    seen_stamp[start] = stamp;

    for (int length = 1; length <= distance[start]; ++length) {
        uint32_t next_count = 0;
        for (uint32_t index = 0; index < current_count; ++index) {
            uint32_t rank = current[index];
            unrank_perm(rank, n, &perm);
            for (int cut = 2; cut <= n; ++cut) {
                prefix_reverse(&perm, cut);
                uint32_t successor = rank_perm(&perm, n);
                if ((int)distance[successor] + 1 == (int)distance[rank] &&
                    seen_stamp[successor] != stamp) {
                    seen_stamp[successor] = stamp;
                    if (start_nu2 - nu2(&perm, n) >= 2 * length) return length;
                    if (next_count >= total_states) abort();
                    next[next_count++] = successor;
                }
                prefix_reverse(&perm, cut);
            }
        }
        uint32_t *swap = current;
        current = next;
        next = swap;
        current_count = next_count;
    }
    return distance[start];
}

static int direct_paying_path_exact_dfs(
    Perm *perm,
    int n,
    const uint8_t *distance,
    int start_nu2,
    int depth,
    int limit,
    int *cuts
) {
    uint32_t rank = rank_perm(perm, n);
    if (depth == limit) return 0;
    for (int cut = 2; cut <= n; ++cut) {
        prefix_reverse(perm, cut);
        uint32_t successor = rank_perm(perm, n);
        if ((int)distance[successor] + 1 == (int)distance[rank]) {
            cuts[depth] = cut;
            if (depth + 1 == limit &&
                start_nu2 - nu2(perm, n) >= 2 * limit) {
                prefix_reverse(perm, cut);
                return limit;
            }
            int result = direct_paying_path_exact_dfs(
                perm, n, distance, start_nu2, depth + 1, limit, cuts
            );
            if (result != 0) {
                prefix_reverse(perm, cut);
                return result;
            }
        }
        prefix_reverse(perm, cut);
    }
    return 0;
}

static int direct_paying_path(
    Perm *perm,
    int n,
    const uint8_t *distance,
    int start_nu2,
    int *cuts
) {
    for (int limit = 1; limit <= 3; ++limit) {
        int result = direct_paying_path_exact_dfs(
            perm, n, distance, start_nu2, 0, limit, cuts
        );
        if (result != 0) return result;
    }
    return 0;
}

static void dump_frontier_row(
    FILE *handle,
    const Perm *perm,
    int n,
    int distance,
    int gap2,
    int macro_depth,
    const int *cuts
) {
    Counts counts = hunter_counts(perm, n);
    fprintf(handle, "%d\t", n);
    for (int i = 0; i < n; ++i) {
        if (i) fputc(',', handle);
        fprintf(handle, "%d", perm->value[i]);
    }
    fprintf(
        handle,
        "\t%d\t%d\t%d\t%d\t%d\t",
        distance,
        counts.singletons,
        counts.blocks,
        gap2,
        macro_depth
    );
    for (int i = 0; i < macro_depth; ++i) {
        if (i) fputc(',', handle);
        fprintf(handle, "%d", cuts[i]);
    }
    fputc('\n', handle);
}

static int audit_n(int n, FILE *frontier_dump) {
    uint32_t total = fact[n];
    uint8_t *distance = (uint8_t *)malloc(total);
    uint32_t *queue = (uint32_t *)malloc((size_t)total * sizeof(uint32_t));
    uint32_t *current = (uint32_t *)malloc((size_t)total * sizeof(uint32_t));
    uint32_t *next = (uint32_t *)malloc((size_t)total * sizeof(uint32_t));
    uint32_t *seen_stamp = (uint32_t *)calloc(total, sizeof(uint32_t));
    if (!distance || !queue || !current || !next || !seen_stamp) {
        fprintf(stderr, "allocation failed for n=%d\n", n);
        free(distance); free(queue); free(current); free(next); free(seen_stamp);
        return 2;
    }
    memset(distance, UNSEEN, total);

    uint32_t terminal_count = seed_terminals(n, distance, queue);
    uint32_t head = 0;
    uint32_t tail = terminal_count;
    Perm perm;
    while (head < tail) {
        uint32_t rank = queue[head++];
        unrank_perm(rank, n, &perm);
        uint8_t successor_distance = (uint8_t)(distance[rank] + 1u);
        for (int cut = 2; cut <= n; ++cut) {
            prefix_reverse(&perm, cut);
            uint32_t successor = rank_perm(&perm, n);
            if (distance[successor] == UNSEEN) {
                distance[successor] = successor_distance;
                queue[tail++] = successor;
            }
            prefix_reverse(&perm, cut);
        }
    }
    if (tail != total) {
        fprintf(stderr, "BFS reached %u of %u states at n=%d\n", tail, total, n);
        free(distance); free(queue); free(current); free(next); free(seen_stamp);
        return 1;
    }

    int max_distance = 0;
    int max_gap2 = -1000000;
    int max_nonterminal_gap2 = -1000000;
    uint64_t frontier_count = 0;
    uint64_t setup_only = 0;
    uint64_t macro_hist[MAX_N + 1] = {0};
    uint32_t stamp = 0;

    for (uint32_t rank = 0; rank < total; ++rank) {
        unrank_perm(rank, n, &perm);
        int distance_value = distance[rank];
        int potential2 = nu2(&perm, n);
        int gap2 = 2 * distance_value - potential2;
        if (distance_value > max_distance) max_distance = distance_value;
        if (gap2 > max_gap2) max_gap2 = gap2;
        if (distance_value == 0) continue;
        if (gap2 > max_nonterminal_gap2) max_nonterminal_gap2 = gap2;
    }

    if (n >= 4) {
        for (uint32_t rank = 0; rank < total; ++rank) {
            if (distance[rank] == 0) continue;
            unrank_perm(rank, n, &perm);
            int start_nu2 = nu2(&perm, n);
            int gap2 = 2 * (int)distance[rank] - start_nu2;
            if (gap2 != max_nonterminal_gap2) continue;
            ++frontier_count;

            int best_first_drop2 = -1000000;
            for (int cut = 2; cut <= n; ++cut) {
                prefix_reverse(&perm, cut);
                uint32_t successor = rank_perm(&perm, n);
                if ((int)distance[successor] + 1 == (int)distance[rank]) {
                    int drop2 = start_nu2 - nu2(&perm, n);
                    if (drop2 > best_first_drop2) best_first_drop2 = drop2;
                }
                prefix_reverse(&perm, cut);
            }
            if (best_first_drop2 < 2) ++setup_only;

            ++stamp;
            if (stamp == 0) {
                memset(seen_stamp, 0, (size_t)total * sizeof(uint32_t));
                ++stamp;
            }
            int macro = shortest_paying_optimal_macro(
                rank, n, distance, total, current, next, seen_stamp, stamp
            );
            if (macro < 0 || macro > MAX_N) abort();

            int cuts[3] = {0, 0, 0};
            int direct_macro = direct_paying_path(
                &perm, n, distance, start_nu2, cuts
            );
            if (direct_macro == 0 || direct_macro != macro) {
                fprintf(
                    stderr,
                    "frontier macro disagreement n=%d rank=%u general=%d direct=%d\n",
                    n,
                    rank,
                    macro,
                    direct_macro
                );
                abort();
            }
            ++macro_hist[macro];
            if (frontier_dump) {
                dump_frontier_row(
                    frontier_dump,
                    &perm,
                    n,
                    distance[rank],
                    gap2,
                    macro,
                    cuts
                );
            }
        }
    }

    printf("%d\t%u\t%u\t%d\t%d\t", n, total, terminal_count, max_distance, max_gap2);
    if (max_nonterminal_gap2 < -999999) printf("NA\t");
    else printf("%d\t", max_nonterminal_gap2);
    printf("%llu\t%llu", (unsigned long long)frontier_count, (unsigned long long)setup_only);
    for (int depth = 1; depth <= 4; ++depth) {
        printf("\t%llu", (unsigned long long)macro_hist[depth]);
    }
    putchar('\n');

    free(distance); free(queue); free(current); free(next); free(seen_stamp);
    return 0;
}

int main(int argc, char **argv) {
    init_fact();
    int max_n = argc > 1 ? atoi(argv[1]) : 10;
    if (max_n < 2 || max_n > MAX_N || (max_n % 2) != 0) {
        fprintf(stderr, "max_n must be even and lie in [2,%d]\n", MAX_N);
        return 2;
    }

    FILE *frontier_dump = NULL;
    if (argc == 4) {
        if (strcmp(argv[2], "--dump-frontier") != 0) {
            fprintf(stderr, "usage: %s [max_n [--dump-frontier PATH]]\n", argv[0]);
            return 2;
        }
        frontier_dump = fopen(argv[3], "w");
        if (!frontier_dump) {
            perror(argv[3]);
            return 2;
        }
        fputs("n\tstate\tdistance\tS\tB\tgap2\tmacro_depth\tcuts\n", frontier_dump);
    } else if (argc != 1 && argc != 2) {
        fprintf(stderr, "usage: %s [max_n [--dump-frontier PATH]]\n", argv[0]);
        return 2;
    }

    puts("n\tstates\tterminals\tmax_distance\tmax_gap2\tmax_nonterminal_gap2\tfrontier_states\tsetup_only_frontier\tmacro_depth1\tmacro_depth2\tmacro_depth3\tmacro_depth4");
    for (int n = 2; n <= max_n; n += 2) {
        int status = audit_n(n, frontier_dump);
        if (status != 0) {
            if (frontier_dump) fclose(frontier_dump);
            return status;
        }
    }
    if (frontier_dump) fclose(frontier_dump);
    return 0;
}
