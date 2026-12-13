# Strategy improvement for the reveal game: design before code

Why value iteration thrashes (measured: 6.7B lift-steps, pending
oscillating ~1.5M at seeded cap-5 13/8): the two-sided fixpoint
propagates value changes through enormous attractor basins; near
break-even rungs the high measure circulates sub-flip corrections
around long cycles indefinitely.

The replacement: policy (strategy) improvement.
- A policy fixes the PLAYER's action per explored state. Evaluating a
  policy is ONE-SIDED: only the adversary's max over the chosen
  action's outcomes remains - a Bellman pass over a graph with
  out-degree = outcome count, no min-over-actions. Linearly
  conditioned; each evaluation is a few passes.
- Improvement: switch any state whose best alternative action beats
  its current value; standard monotonicity gives termination in
  finitely many switches (typically tens of rounds).
- Warm start: the seeded certificate's actions where available,
  arbitrary-first-action elsewhere.

Hostile-referee notes (before any code):
1. Break-even cycles under clean accounting: evaluation must carry the
   packed (credit, stall) lexicographic exactly as the solver does, or
   degenerate zero-cycles evaluate wrongly. Same packed arithmetic,
   one-sided.
2. Improvement with adversarial outcomes must compare the same
   worst-case transfer the verifier checks - reuse cleanTransfer.
3. The explored-fringe interaction: policy improvement over a LAZY
   graph risks oscillating exploration; fix the explored set per
   improvement phase (explore only between phases, guided by the
   current policy's frontier).
4. Validation gate: reproduce the verified rungs (7/4, 12/7, 5/3 at
   cap 4) trace-consistent, then the cap-5 seeded 13/8 becomes the
   first real target; every feasible verdict still passes the full
   three-layer chain before it counts.
