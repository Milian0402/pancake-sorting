#pragma once
#include "pancakes.h"
struct pancake_book;
enum Method {
    GP,
    DirectGP,
    Chitturi,
    Quick,
    Sprint,
    Balanced,
    Short,
    PriorSprint,
    PriorBalanced,
    PriorShort,
    ArrayPolicy,
    MethodCount
};
constexpr const char *names[] = {"gates",      "gates-direct", "chitturi", "quick",
                                 "sprint",     "balanced",     "short",    "sprint82",
                                 "balanced82", "short82",      "array"};
int existing(const pancake_book *, Method, bool, const int *, int, int *, int *);
int checkedPrefix(const int *, int);
bool replay(const int *, int, const int *, int);
int compare(Method, bool, const int *, int, int *);
struct Coverage {
    long long direct = 0, paid = 0, terminal = 0, simple = 0, exact = 0, other = 0, refinement = 0,
              length = 0;
};
int auditG(const int *, int, int *, bool);
Coverage auditC(const int *, int, int *);

void *open_prior(const char *);
void close_prior(void *);
int prior(void *, int, bool, const int *, int, int *, int *);
