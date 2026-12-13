// Pin both native source units, all included headers and generated tables
// from the merged revision in a separate translation unit. Rename only
// symbols so the two versions can be measured in the same process.
#define pancake merged_solver
#define pancake_mode old_mode
#define pancake_status old_status
#define pancake_source old_source
#define pancake_book old_book
#define pancake_steps old_steps
#define pancake_cap old_cap
#define pancake_check old_check
#define pancake_solve old_solve
#define pancake_open old_open
#define pancake_close old_close
#define pancake_scale_cap old_scale_cap
#define pancake_scale_check old_scale_check
#define pancake_scale old_scale
#include "pancakes.cpp"
#include "scale.cpp"

void *open_prior(const char *path) {
    return old_open(path);
}
void close_prior(void *handle) {
    old_close(static_cast<old_book *>(handle));
}
int prior(void *handle, int mode, bool checked, const int *x, int n, int *out, int *source) {
    auto book = static_cast<old_book *>(handle);
    int limit = checked ? 2 * n + 32 : merged_solver::scale::cap(n);
    if (n <= 4096) {
        int k;
        if (checked)
            k = old_solve(x, n, mode, out, limit, source);
        else {
            int m = n;
            while (m && x[m - 1] == m - 1)
                --m;
            if (!m) {
                *source = ALREADY_SORTED;
                return 0;
            }
            k = n < 256 ? merged_solver::candidates<uint8_t>(x, n, m, mode, out, limit, *source)
                        : merged_solver::candidates<uint16_t>(x, n, m, mode, out, limit, *source);
        }
        if (k != PANCAKE_MISS)
            return k;
    }
    *source = 100;
    int samples = mode == 0 ? 0 : mode == 1 ? 8 : 32;
    if (checked)
        return old_scale(book, x, n, samples, out, limit, nullptr);
    merged_solver::scale::Counters steps;
    auto word = merged_solver::scale::propose(book->data, x, n, samples, steps);
    std::copy(word.begin(), word.end(), out);
    return int(word.size());
}
