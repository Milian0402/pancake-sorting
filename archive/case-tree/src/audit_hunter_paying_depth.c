/* Exact all-state audit of bounded paying macros for Hunter's potential.
 *
 * For every even n <= 10 and every nonterminal permutation pi, find the
 * minimum length l of a prefix-reversal word w satisfying
 *
 *     nu(pi) - nu(w(pi)) >= l,
 *
 * where nu = 3S/2 + 2B is Hunter's paired cyclic potential. The word need
 * not lie on a shortest path to a terminal. This tests whether the depth-three
 * phenomenon on the exact potential frontier extends to all states.
 *
 * Finite evidence only. No uniform depth bound or arbitrary-n strategy follows.
 *
 * Build:
 *   cc -O3 -std=c11 -Wall -Wextra -Wpedantic \
 *      src/audit_hunter_paying_depth.c -o audit_hunter_paying_depth
 * Run:
 *   ./audit_hunter_paying_depth 10 \
 *      --dump-max /tmp/hunter_paying_depth_max.tsv
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX_N 10
#define NOT_FOUND 255u

typedef struct {
    uint8_t value[MAX_N];
} Perm;

typedef struct {
    int singletons;
    int blocks;
} Counts;

static uint32_t fact[MAX_N + 1];

static void init_fact(void) {
    fact[0] = 1;
    for (int i = 1; i <= MAX_N; ++i) {
        fact[i] = fact[i - 1] * (uint32_t)i;
    }
}

static int select_kth(uint16_t mask, int k) {
    for (int value = 0; value < MAX_N; ++value) {
        if ((mask & (uint16_t)(1u << value)) == 0) {
            continue;
        }
        if (k-- == 0) {
            return value;
        }
    }
    abort();
}

static void unrank_perm(uint32_t rank, int n, Perm *perm) {
    uint16_t unused = (uint16_t)((1u << n) - 1u);
    for (int index = 0; index < n; ++index) {
        uint32_t place = fact[n - 1 - index];
        int digit = (int)(rank / place);
        rank %= place;
        int value = select_kth(unused, digit);
        perm->value[index] = (uint8_t)value;
        unused = (uint16_t)(unused & ~(uint16_t)(1u << value));
    }
}

static void prefix_reverse(Perm *perm, int cut) {
    for (int left = 0, right = cut - 1; left < right; ++left, --right) {
        uint8_t temporary = perm->value[left];
        perm->value[left] = perm->value[right];
        perm->value[right] = temporary;
    }
}

static int target_adjacent(int left, int right, int n) {
    int difference = (left - right + n) % n;
    return difference == 1 || difference == n - 1;
}

static int is_terminal(const Perm *perm, int n) {
    for (int index = 1; index < n; ++index) {
        if (!target_adjacent(perm->value[index - 1], perm->value[index], n)) {
            return 0;
        }
    }
    return 1;
}

static Counts hunter_counts(const Perm *perm, int n) {
    int position[MAX_N];
    int run_id[MAX_N];
    int run = 0;
    for (int index = 0; index < n; ++index) {
        position[perm->value[index]] = index;
    }
    run_id[0] = 0;
    for (int index = 1; index < n; ++index) {
        if (!target_adjacent(perm->value[index - 1], perm->value[index], n)) {
            ++run;
        }
        run_id[index] = run;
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

static int exact_depth_dfs(
    Perm *perm,
    int n,
    int start_nu2,
    int depth,
    int limit,
    int previous_cut,
    int *cuts
) {
    if (depth == limit) {
        return start_nu2 - nu2(perm, n) >= 2 * limit;
    }

    for (int cut = 2; cut <= n; ++cut) {
        /* Equal adjacent reversals cancel, so they cannot occur in a shortest
         * paying word. */
        if (cut == previous_cut) {
            continue;
        }
        prefix_reverse(perm, cut);
        cuts[depth] = cut;
        if (exact_depth_dfs(
                perm,
                n,
                start_nu2,
                depth + 1,
                limit,
                cut,
                cuts
            )) {
            prefix_reverse(perm, cut);
            return 1;
        }
        prefix_reverse(perm, cut);
    }
    return 0;
}

static int shortest_paying_depth(Perm *perm, int n, int *cuts) {
    int start_nu2 = nu2(perm, n);
    for (int limit = 1; limit <= n; ++limit) {
        if (exact_depth_dfs(perm, n, start_nu2, 0, limit, 0, cuts)) {
            return limit;
        }
    }
    return 0;
}

static void print_state(FILE *handle, const Perm *perm, int n) {
    for (int index = 0; index < n; ++index) {
        if (index != 0) {
            fputc(',', handle);
        }
        fprintf(handle, "%u", (unsigned)perm->value[index]);
    }
}

static void dump_max_rows(
    FILE *handle,
    int n,
    const uint8_t *depths,
    int maximum_depth
) {
    uint32_t total = fact[n];
    Perm perm;
    for (uint32_t rank = 0; rank < total; ++rank) {
        if ((int)depths[rank] != maximum_depth) {
            continue;
        }
        unrank_perm(rank, n, &perm);
        Counts counts = hunter_counts(&perm, n);
        int start_nu2 = 3 * counts.singletons + 4 * counts.blocks;
        int cuts[MAX_N] = {0};
        int depth = shortest_paying_depth(&perm, n, cuts);
        if (depth != maximum_depth) {
            fprintf(stderr, "witness regeneration disagreement n=%d rank=%u\n", n, rank);
            abort();
        }

        Perm final = perm;
        for (int index = 0; index < depth; ++index) {
            prefix_reverse(&final, cuts[index]);
        }
        int final_nu2 = nu2(&final, n);
        if (start_nu2 - final_nu2 < 2 * depth) {
            fprintf(stderr, "nonpaying retained witness n=%d rank=%u\n", n, rank);
            abort();
        }

        fprintf(handle, "%d\t", n);
        print_state(handle, &perm, n);
        fprintf(
            handle,
            "\t%d\t%d\t%d\t%d\t",
            counts.singletons,
            counts.blocks,
            start_nu2,
            depth
        );
        for (int index = 0; index < depth; ++index) {
            if (index != 0) {
                fputc(',', handle);
            }
            fprintf(handle, "%d", cuts[index]);
        }
        fprintf(handle, "\t%d\n", final_nu2);
    }
}

static int audit_n(int n, FILE *max_dump) {
    uint32_t total = fact[n];
    uint8_t *depths = (uint8_t *)malloc(total);
    if (!depths) {
        fprintf(stderr, "allocation failed for n=%d\n", n);
        return 2;
    }
    memset(depths, NOT_FOUND, total);

    uint64_t histogram[MAX_N + 1] = {0};
    uint64_t terminals = 0;
    int maximum_depth = 0;
    Perm perm;

    for (uint32_t rank = 0; rank < total; ++rank) {
        unrank_perm(rank, n, &perm);
        if (is_terminal(&perm, n)) {
            depths[rank] = 0;
            ++terminals;
            continue;
        }

        int cuts[MAX_N] = {0};
        int depth = shortest_paying_depth(&perm, n, cuts);
        if (depth <= 0 || depth > n) {
            fprintf(stderr, "no paying macro found through depth n for n=%d rank=%u\n", n, rank);
            free(depths);
            return 1;
        }
        depths[rank] = (uint8_t)depth;
        ++histogram[depth];
        if (depth > maximum_depth) {
            maximum_depth = depth;
        }
    }

    uint64_t nonterminal = (uint64_t)total - terminals;
    uint64_t histogram_total = 0;
    for (int depth = 1; depth <= MAX_N; ++depth) {
        histogram_total += histogram[depth];
    }
    if (histogram_total != nonterminal) {
        fprintf(stderr, "histogram mismatch at n=%d\n", n);
        free(depths);
        return 1;
    }

    printf(
        "%d\t%u\t%llu\t%llu\t%d",
        n,
        total,
        (unsigned long long)terminals,
        (unsigned long long)nonterminal,
        maximum_depth
    );
    for (int depth = 1; depth <= MAX_N; ++depth) {
        printf("\t%llu", (unsigned long long)histogram[depth]);
    }
    putchar('\n');

    if (max_dump && maximum_depth > 0) {
        dump_max_rows(max_dump, n, depths, maximum_depth);
    }
    free(depths);
    return 0;
}

int main(int argc, char **argv) {
    init_fact();
    int max_n = 10;
    const char *dump_path = NULL;

    if (argc >= 2) {
        max_n = atoi(argv[1]);
    }
    if (argc == 4) {
        if (strcmp(argv[2], "--dump-max") != 0) {
            fprintf(stderr, "usage: %s [max_n [--dump-max PATH]]\n", argv[0]);
            return 2;
        }
        dump_path = argv[3];
    } else if (argc != 1 && argc != 2) {
        fprintf(stderr, "usage: %s [max_n [--dump-max PATH]]\n", argv[0]);
        return 2;
    }
    if (max_n < 2 || max_n > MAX_N || (max_n % 2) != 0) {
        fprintf(stderr, "max_n must be even and lie in [2,%d]\n", MAX_N);
        return 2;
    }

    FILE *max_dump = NULL;
    if (dump_path) {
        max_dump = fopen(dump_path, "w");
        if (!max_dump) {
            perror(dump_path);
            return 2;
        }
        fputs("n\tstate\tS\tB\tnu2\tmacro_depth\tcuts\tfinal_nu2\n", max_dump);
    }

    fputs("n\tstates\tterminals\tnonterminal\tmax_paying_depth", stdout);
    for (int depth = 1; depth <= MAX_N; ++depth) {
        printf("\tdepth%d", depth);
    }
    putchar('\n');

    for (int n = 2; n <= max_n; n += 2) {
        int status = audit_n(n, max_dump);
        if (status != 0) {
            if (max_dump) {
                fclose(max_dump);
            }
            return status;
        }
    }

    if (max_dump) {
        fclose(max_dump);
    }
    return 0;
}
