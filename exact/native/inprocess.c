// Optional foreign interface for single-threaded calls from a standalone process.
// The exported Lean function consumes two lists and returns a Boolean.
// Build only with the Lean toolchain pinned in the repository.
#include <lean/lean.h>
#include <stdint.h>

void lean_initialize(void);
lean_object *initialize_QuickCheck(uint8_t builtin);
uint8_t exact_pancake_accept(lean_object *, lean_object *);
int exact32(const unsigned char *, int, unsigned char *, uint64_t);

static int loaded = 0;

__attribute__((visibility("default"))) int ready32(void) {
    if (loaded)
        return loaded;
    lean_initialize();
    lean_object *result = initialize_QuickCheck(1);
    lean_io_mark_end_initialization();
    loaded = lean_io_result_is_ok(result) ? 1 : -1;
    lean_dec(result);
    return loaded;
}

static lean_object *pack_numbers(const unsigned char *a, int size) {
    lean_object *tail = lean_box(0);
    while (size > 0) {
        lean_object *t = lean_alloc_ctor(1, 2, 0);
        lean_ctor_set(t, 0, lean_box(a[--size]));
        lean_ctor_set(t, 1, tail);
        tail = t;
    }
    return tail;
}

__attribute__((visibility("default"))) int check32(const unsigned char *p, int n,
                                                   const unsigned char *w, int d) {
    if (loaded != 1 || n < 0 || n > 32 || d < 0 || d > 2 * n || (n && !p) || (d && !w))
        return 0;
    return exact_pancake_accept(pack_numbers(p, n), pack_numbers(w, d));
}

__attribute__((visibility("default"))) int checked32(const unsigned char *p, int n,
                                                     unsigned char *w, uint64_t limit) {
    if (loaded != 1)
        return -5;
    int d = exact32(p, n, w, limit);
    if (d < 0)
        return d;
    return check32(p, n, w, d) ? d : -6;
}
