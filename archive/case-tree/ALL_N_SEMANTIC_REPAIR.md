# All-size semantic repair for the 1799/1100 route

This branch starts from the fail-closed head of PR #60. It must not make the
global gate green merely from finite counts.

## Anchored terminal scan

The bounded policy state is a projection of a physical ghost state

```text
(anchor component, anchor entry port, anchor return port,
 visited nonbacktracking target-component prefix, cursor component,
 cursor predecessor, bounded visible window).
```

The anchor return port is the same endpoint for a singleton anchor and the
opposite endpoint for a block anchor. The active observation is always made at
the cursor component's free port, not at its predecessor port.

On the simple physical target-component cycle, the observed neighbor is either

1. the anchor through its return port, in which case every component has been
   visited and the stack is one target cycle; or
2. a component not in the ghost prefix, in which case the prefix grows by one.

Canonical endpoint ids are representation-local and are never used as the
visited-set rank. Forgetting changes only the bounded visible window and leaves
the ghost prefix unchanged. The finite policy checker must remove every
physically advancing observation edge before checking the residual zero-cost
DAG.

The implementation needs a size-parametric Lean theorem for the simple-cycle
walk and a policy-to-theorem bridge that checks every retained action uses the
correct physical ports.

## Typed star route

The `9-1c-p` transition must be selected by an explicit physical guard at the
`9-1-c` parent, not by assigning semantics to `*` after reconstruction.

The guard observes the target predecessor of singleton `H`. The star route is
available exactly when the preceding physical committed component is
nontrivial, ends at `G`, and the realized `G-H` target bond is committed. Every
other observation result must route to an existing ordinary child.

At component level, expanding the distinguished quotient component by `H`
must commute with every component-boundary prefix reversal. The proof must be
closed under arbitrary finite traces and commit-all resets, preserve the
committed-component potential, expand terminal quotient runs to terminal full
runs, and strictly lower the size rank.

## Gate

The global gate may set the following fields only from the new arbitrary-size
bridges:

```text
physical_component_cycle_simulation_proved
block_anchor_return_port_proved
forgotten_component_identity_preserved
anchor_close_iff_all_components_visited
arbitrary_trace_lifting_instantiated
physical_parent_coverage_proved
```

All six fields must remain false until their Lean theorem and independent
runtime bridge both pass.