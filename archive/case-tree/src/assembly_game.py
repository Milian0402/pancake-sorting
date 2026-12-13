#!/usr/bin/env python3
"""The refusal-economy game: exact solution of the attachment ledger.

Model (hostile-refereed rules, each grounded in a measured artifact):
- The player runs the steered assembly: chases mint stocks with free
  orientation choice (the 23-leaf census), P2s fire ready (5 flips)
  when the adversary ACCEPTS attachment, fallback (6 flips) when he
  REFUSES.
- A refusal inserts a real junk element at the delivery point. The
  player may TRACK up to K-2 junk identities (two of the cap's tokens
  carry the stocks). A refusal by a TRACKED element is impossible:
  tracked junk's position is known, the player routes delivery around
  it (this is the tracking dividend; its cost is the token).
- The adversary refuses with a FRESH element whenever one exists
  outside the tracked set; fresh junk becomes trackable next round.
  With the player's memory full (K-2 tracked), the adversary recycles:
  he may UNTRACK one element per round by forcing the player to spend
  its token elsewhere (the domino-ladder lever: a delivery that
  reverses parked material makes one tracked identity stale). Rate:
  one staleness per fallback P2 (its extra flip is the reversal).
- Payoffs per P2 slot: accept = 5 flips + 12 chase-flips (2 P1s),
  refuse = 6 + 12. Mean payoff per 11 singleton-units.

The game: states (tracked j in 0..K-2, staleness pending s in 0/1);
adversary picks refuse-fresh / refuse-recycle (only if memory full or
staleness available) / accept (forced when no fresh junk and no
recycle); player picks track/replace after each round. Solved exactly
by value iteration over the finite mean-payoff game (tiny).

This is a MODEL of the economy, not a certificate: a positive verdict
directs the certificate hunt; it proves nothing by itself.
"""
from fractions import Fraction

def solve(K, horizon=4000):
    # states: (tracked, stale_pending)
    states = [(j, s) for j in range(0, max(K-1, 1)) for s in (0, 1)]
    V = {st: Fraction(0) for st in states}
    for _ in range(horizon):
        NV = {}
        for (j, s) in states:
            options = []
            # adversary refuse-fresh: available unless player tracks all
            # fresh supply lanes; fresh always exists in the abstract
            # worst case UNLESS memory covers the delivery neighborhood:
            # j = K-2 (full) means the neighborhood is pinned -> fresh
            # refusal blocked, adversary must recycle or accept.
            full = (j == K - 2)
            if not full:
                # refuse with fresh junk; player tracks it (j+1)
                options.append(Fraction(18) + V[(min(j+1, K-2), s)])
            else:
                if s == 1:
                    # recycle: staleness consumed, one identity lost
                    options.append(Fraction(18) + V[(j-1, 0)])
                # accept is forced if no recycle available
                options.append(Fraction(17) + V[(j, 1 if not s else s)])
            # adversary picks the MAX cost option
            NV[(j, s)] = max(options)
        V = NV
    # mean payoff per round from the empty state
    lo = V[(0, 0)] / horizon
    return lo

print("refusal-economy exact mean cost per P2-slot (18 = all-refuse baseline, 17 = all-accept):")
for K in range(3, 9):
    m = solve(K)
    rho = 18 - m
    c = (Fraction(18) - rho) / 11
    print(f"  K={K}: mean flips = {float(m):.4f}  rho* = {float(rho):.4f}  c = {float(c):.5f}"
          + ("  <-- BEATS 18/11" if c < Fraction(18,11) else ""))
print(f"\nthresholds: rho >= 1/8 -> c <= 13/8 = 1.625; 18/11 = {float(Fraction(18,11)):.5f}")
