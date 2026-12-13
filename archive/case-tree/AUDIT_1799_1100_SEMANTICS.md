# Hostile audit of the candidate 1799/1100 proof

This branch starts from `5fbc904e81a60e50fe9348258165e2903a337168` and does not change the claimed algorithm. It exists to attack the two semantic bridges that are not established merely by the finite certificate counts.

## Anchored terminal policies

Check, for every reachable marked policy state and every physical materialization, that the marker pair `(anchor,cursor)` is the image of one nonbacktracking walk in the contracted target-component cycle. In particular:

1. the first observation chooses a valid anchor port;
2. a block anchor closes through its opposite external port, not necessarily the stored endpoint id;
3. forgetting cannot erase the information needed to recognize that closure;
4. every `fresh` observation advances to a genuinely unvisited physical component;
5. every synthetic `anchor-close` row corresponds to the whole physical component cycle being exhausted;
6. no unvisited component remains when the policy enters the terminal sink.

The three elementary lemmas in `proof/AnchoredScan.lean` are insufficient unless a checked simulation invariant connects policy transitions to the list prefix used there.

## Star premise

Check that the executable dispatcher, not an interpretation assigned after the fact, proves that every physical state routed to `9-1c-p` contains the guarded nonempty predecessor component ending `G-H`, and that all complementary parent configurations route elsewhere. String reconstruction of `_ H` as `_ ~G*H` is not by itself a physical coverage proof.

## Acceptance

The candidate bound remains valid only if these bridges are proved for arbitrary stack size or replaced by a finite physical strategy. Any missing invariant must make the global gate fail closed again.
