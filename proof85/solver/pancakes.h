#pragma once

#ifdef __cplusplus
extern "C" {
#endif

enum pancake_mode { PANCAKE_SPRINT = 0, PANCAKE_BALANCED = 1, PANCAKE_SHORT = 2 };
enum pancake_status {
    PANCAKE_MISS = -1,
    PANCAKE_INVALID = -2,
    PANCAKE_RANGE = -3,
    PANCAKE_INTERNAL = -4
};
enum pancake_source {
    ALREADY_SORTED,
    EXACT_PREFIX,
    EXACT_STRIDE,
    INTERVALS,
    FORWARD,
    PRIOR_FORWARD,
    INVERSE,
    CYCLIC,
    PRIOR_INVERSE,
    WIDE,
    PRIOR_WIDE,
    QUICK_PEEL,
    QUICK_ARRAY,
    QUICK_RUNS,
    QUICK_INDEX,
    QUICK_RETRY,
    QUICK_REPAIR,
    QUICK_SPLIT,
    QUICK_NEAR
};

// Inputs are labels 0..n-1 in order from the top. On success the return
// value is a count and out[0..count) contains physical prefix lengths.
// capacity is the number of int slots, at least pancake_cap(n). Inputs
// and output storage must be disjoint. source is optional.
int pancake_cap(int n);
int pancake_solve(const int *input, int n, int mode, int *out, int capacity, int *source);
// Low latency proposal, checked against pancake_scale_cap(n) and replayed.
// Returns PANCAKE_MISS if it cannot meet the budget. The Python front end
// then tries sprint or the large-stack solver.
int pancake_quick(const int *input, int n, int *out, int capacity, int *source);
// Same contract as pancake_quick. May favor closer targets or split a
// half-stride into shorter cuts when reversing a literal array.
int pancake_array(const int *input, int n, int *out, int capacity, int *source);
// Explicit replay, including the legality of all cuts and final order.
// A result of 1 means success. No flip-count budget is applied here.
int pancake_check(const int *input, int n, const int *word, int count);

// A book owns immutable proof data. It may be shared by independent calls.
// Free it after all users finish. NULL indicates a load or allocation error.
struct pancake_book;
struct pancake_book *pancake_open(const char *directory);
void pancake_close(struct pancake_book *book);
struct pancake_steps {
    int episodes, lookups, closings, endings, joins, setups;
};
int pancake_scale_cap(int n);
// For the literal book traversal use samples=-1. Zero also exploits direct
// joins. Positive counts try this many possible setups (up to 64 per step).
// The caller owns capacity >= pancake_scale_cap(n) output slots.
int pancake_scale(const struct pancake_book *book, const int *input, int n, int samples, int *out,
                  int capacity, struct pancake_steps *steps);
// Replay with amortized logarithmic work per flip, accepting longer words too.
int pancake_scale_check(const int *input, int n, const int *word, int count);

#ifdef __cplusplus
}
#endif
