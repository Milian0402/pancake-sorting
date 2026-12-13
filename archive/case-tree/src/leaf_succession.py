#!/usr/bin/env python3
"""Swing 7 step 1: how much recurrence structure does the leaf file carry?

The record coefficient of the published proof is pinned by recurrent cycles
of zero-slack leaves, not by isolated leaves: a leaf outside every cycle of
the succession graph fires at most once per sort and contributes O(1). If
the succession graph derivable from the archived leaf file has small tight
strongly connected components, targeted surgery shrinks accordingly; if the
file's final states are anonymous at the dispatch anchor, the file provably
cannot carry recurrence information and reconstruction of the unarchived
case tree is unavoidable. This script measures which.

Succession semantics (complete over-approximation, safe for upper-bound
claims): leaf Y can follow leaf X unless the visible top structure of X's
final state contradicts Y's initial pattern. States are top-anchored; `_`
resolves to any (possibly empty) run sequence, so the only refutable
conflict is a singleton-vs-block kind mismatch inside the gapless head
shared by both states. Every possibility the file leaves open is admitted,
so any cycle of the true policy is a cycle here.

Outputs: dispatch-information census, edge statistics, SCC structure of the
zero-slack subgraph, self-loop census for the tight leaves, and the exact
consequence for weight perturbation.
"""

from __future__ import annotations

import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from verify_published_certificate import parse_certificate, read_certificate

SCALE = (18, 24, 11)  # (singleton, block, flip) published weights


def objects(state: str) -> list[str]:
    return [o for o in state.replace("|", " ").split() if o]


def kind(obj: str) -> str:
    if obj == "_":
        return "_"
    if "~" in obj or "*" in obj:
        return "B"
    return "S"


def head(state: str) -> str:
    """Gapless visible prefix at the stack top, as a kind string."""
    out = []
    for obj in objects(state):
        k = kind(obj)
        if k == "_":
            break
        out.append(k)
    return "".join(out)


def compatible(final_head: str, initial_head: str) -> bool:
    """Complete over-approximation of `initial pattern can be the next
    observation after this final state`."""
    overlap = min(len(final_head), len(initial_head))
    return final_head[:overlap] == initial_head[:overlap]


def tarjan_scc(n: int, succ: list[list[int]]) -> list[list[int]]:
    index = [0] * n
    low = [0] * n
    on_stack = [False] * n
    assigned = [False] * n
    counter = 1
    stack: list[int] = []
    sccs: list[list[int]] = []
    for root in range(n):
        if index[root]:
            continue
        work = [(root, 0)]
        while work:
            node, pointer = work[-1]
            if pointer == 0:
                index[node] = low[node] = counter
                counter += 1
                stack.append(node)
                on_stack[node] = True
            advanced = False
            while pointer < len(succ[node]):
                child = succ[node][pointer]
                pointer += 1
                if not index[child]:
                    work[-1] = (node, pointer)
                    work.append((child, 0))
                    advanced = True
                    break
                if on_stack[child]:
                    low[node] = min(low[node], index[child])
            if advanced:
                continue
            work.pop()
            if low[node] == index[node]:
                component = []
                while True:
                    member = stack.pop()
                    on_stack[member] = False
                    assigned[member] = True
                    component.append(member)
                    if member == node:
                        break
                sccs.append(component)
            if work:
                parent, _ = work[-1]
                low[parent] = min(low[parent], low[node])
    return sccs


def main() -> None:
    text = read_certificate(
        Path("data/published_18_11_certificate.txt.gz")).decode()
    cases = parse_certificate(text)
    a, b, c = SCALE

    slack = []
    heads_final = []
    heads_initial = []
    for case in cases:
        drop = a * (-case.delta_singletons) + b * (-case.delta_blocks)
        slack.append(drop - c * case.flips)
        heads_final.append(head(case.states[-1]))
        heads_initial.append(head(case.states[0]))

    tight = [i for i, s in enumerate(slack) if s == 0]
    print(f"leaves: {len(cases)}; zero-slack: {len(tight)}")

    print("\n== dispatch information census ==")
    final_top = Counter(h[:1] or "_" for h in heads_final)
    final_head_len = Counter(len(h) for h in heads_final)
    print(f"final-state top kind: {dict(final_top)}")
    print(f"final-state gapless head length: {dict(sorted(final_head_len.items()))}")
    init_top = Counter(h[:1] or "_" for h in heads_initial)
    init_head_len = Counter(len(h) for h in heads_initial)
    print(f"initial-state top kind: {dict(init_top)}")
    print(f"initial head length: {dict(sorted(init_head_len.items()))}")
    tight_final_top = Counter(heads_final[i][:1] or "_" for i in tight)
    print(f"zero-slack finals top kind: {dict(tight_final_top)}")

    print("\n== succession graph (complete over-approximation) ==")
    n = len(cases)
    distinct_final = sorted(set(heads_final))
    distinct_initial = sorted(set(heads_initial))
    print(f"distinct final heads: {len(distinct_final)}; "
          f"distinct initial heads: {len(distinct_initial)}")
    allowed = {}
    for hf in distinct_final:
        allowed[hf] = {hi for hi in distinct_initial if compatible(hf, hi)}
    total_edges = sum(
        sum(1 for j in range(n) if heads_initial[j] in allowed[heads_final[i]])
        for i in range(n))
    excluded = n * n - total_edges
    print(f"ordered pairs: {n * n}; edges admitted: {total_edges}; "
          f"excluded by visible structure: {excluded} "
          f"({100.0 * excluded / (n * n):.2f}%)")

    succ = [[] for _ in tight]
    tight_edges = 0
    for pos, i in enumerate(tight):
        row = allowed[heads_final[i]]
        for qos, j in enumerate(tight):
            if heads_initial[j] in row:
                succ[pos].append(qos)
                tight_edges += 1
    self_loops = sum(1 for pos in range(len(tight)) if pos in succ[pos])
    print(f"\n== zero-slack subgraph ==")
    print(f"nodes: {len(tight)}; edges: {tight_edges}; "
          f"self-loops: {self_loops}")
    sccs = tarjan_scc(len(tight), succ)
    nontrivial = [s for s in sccs if len(s) > 1 or s[0] in succ[s[0]]]
    sizes = Counter(len(s) for s in nontrivial)
    print(f"nontrivial SCCs: {len(nontrivial)}; sizes: {dict(sorted(sizes.items()))}")
    if nontrivial:
        largest = max(nontrivial, key=len)
        print(f"largest tight SCC: {len(largest)} of {len(tight)} zero-slack leaves")
        vectors = Counter(
            (cases[tight[pos]].delta_blocks,
             cases[tight[pos]].delta_singletons,
             cases[tight[pos]].flips) for pos in largest)
        print(f"vectors in largest SCC: {dict(vectors)}")

    print("\n== consequence for weight perturbation ==")
    looped_vectors = {
        (cases[tight[pos]].delta_blocks,
         cases[tight[pos]].delta_singletons,
         cases[tight[pos]].flips)
        for pos in range(len(tight)) if pos in succ[pos]}
    print(f"tight vectors with a self-succeeding leaf: {sorted(looped_vectors)}")
    print("each such vector is a standalone cycle constraint: "
          "a*(-s) + b*(-b) >= c*f must hold for it alone")


if __name__ == "__main__":
    main()
