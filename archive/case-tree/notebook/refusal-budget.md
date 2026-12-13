# The refusal-budget ledger

Setting: the assembly observes the gap above the minted stock (free
under clean accounting). Acceptance branch: five-flip P2, saves one
flip. Refusal branch: fallback six-flip P2, exactly baseline. The
adversary must therefore refuse every round to defend the record.

## Why refusal is not free
The "adversary" is the lazily revealed fixed permutation. A refusal
means a real element J sits at the delivery point. The player's case
tree OBSERVES J - refusal converts hidden structure into tracked
information. Sustained refusal must recycle junk through the player's
forgetting horizon, which is precisely the restart-law mechanism
(notebook/restart-rate-attack.md): at information cap K, the refusal
stream defeats tracking at rate at most about 1/(K-1), leaving
acceptance density about (K-2)/(K-1) in the parking economy. The
mapping from the parking model to the full certificate game is NOT
proven - the seeded lanes measure the true composite constant - but
the direction is structural: caps starve refusal.

## The decisive arithmetic
Let rho = certified acceptance density (five-flip P2s per P2 slot).
The bound is c = (18 - rho)/11. Requirements:
- rho >= 1/8 gives c <= 13/8 (BEATS the record; the seeded 13/8 lane
  is exactly the search for an eighth-density certificate at cap 5);
- rho >= 1/3 gives c <= 53/33 < 8/5;
- rho = 1 gives 17/11 (the review's full-replacement figure).
The restart-law cap-5 parking rate (1/4) sits ABOVE the eighth-density
threshold: if even half the parking-economy transfer survives in the
full game, 13/8 closes at cap 5-6. This is consistent with the lane
grinding rather than fast-refuting, and it makes the lane verdict the
direct empirical answer to the smallest interesting question: is
eighth-density acceptance certifiable at cap 5?

## Referee notes (attacking my own ledger)
- The acceptance saving assumes the ready sub-signature (6-of-21) is
  reachable under steering, not just (LL,att); unproven, priced in by
  treating rho as what the LANE certifies, not what the census counts.
- Refusal junk J may double-serve (one element refusing several
  deliveries) if the player's own flips recycle it; the case family
  must include a no-recycle invariant or the ledger double-counts.
- The 1/(K-1) transfer is an analogy until the lane or a direct proof
  lands; nothing here is claimable.
