// The second table contains build-time refinements only. Keeping two
// distinct tables makes the use of any additional word auditable.
namespace refinement {
#include "refinements.inc"
}
static_assert(sizeof(rules) / sizeof(Rule) == 2289);
static_assert(sizeof(refinement::rules) / sizeof(Rule) == 577);
