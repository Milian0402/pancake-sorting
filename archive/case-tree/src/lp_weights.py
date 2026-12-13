#!/usr/bin/env python3
"""Exact LP diagnostic over retained certificates.

Replays every passing certificate in one or more results files against the
case definitions, reduces each to its constraint vector (dS, dB, d), and finds
the best potential weights those certificates can support.

The paying condition for a macro of d flips is

    A*dS + B*dB >= C*d,

where dS and dB are the drops in singleton and block counts. With C
normalized to 1, the asymptotic coefficient of the resulting bound is
max(A, B/2), because each block holds at least two pancakes. This script
minimizes that quantity exactly, in rational arithmetic, subject to every
case keeping at least one paying certificate.

With one results file each case has one certificate and this is a plain LP.
With several files a case may hold several certificates and the coverage
condition is a disjunction; the script then enumerates candidate optima from
the (small) vector alphabet and checks disjunctive feasibility exactly.

Usage:
    python3 src/lp_weights.py cases.tsv results.tsv [more_results.tsv ...]
        [--vectors-out vectors.tsv] [--base A B C]

--base (default 18 24 11) is only used to report which vectors are tight at
those reference weights. stdlib only, no dependencies.
"""

import argparse
import itertools
import sys
from fractions import Fraction


def parse_cases(path):
    cases = {}
    for line in open(path):
        if line.startswith("id\t") or not line.strip():
            continue
        cols = line.rstrip("\n").split("\t")
        tokens = []
        for tok in cols[2].split(";"):
            tokens.append(None if tok == "g" else tuple(map(int, tok.split(","))))
        edges = set()
        if len(cols) > 3 and cols[3]:
            for edge in cols[3].split(","):
                a, b = map(int, edge.split("-"))
                edges.add((a, b))
                edges.add((b, a))
        cases[cols[0]] = (tokens, edges)
    return cases


def flip(state, cut, edges):
    out = []
    merged = [None if t is None else (t[1], t[0]) for t in reversed(state[:cut])]
    for tok in merged + state[cut:]:
        if tok is not None and out and out[-1] is not None and (out[-1][1], tok[0]) in edges:
            out[-1] = (out[-1][0], tok[1])
        else:
            out.append(tok)
    return out


def counts(state):
    singletons = blocks = 0
    for tok in state:
        if tok is None:
            continue
        if tok[0] == tok[1]:
            singletons += 1
        else:
            blocks += 1
    return singletons, blocks


def replay(cases, results_path):
    """Yield (case_id, (dS, dB, d)) for every passing row."""
    for line in open(results_path):
        cols = line.rstrip("\n").split("\t")
        if cols[0] == "id" or len(cols) < 4 or cols[1] != "pass":
            continue
        tokens, edges = cases[cols[0]]
        state = list(tokens)
        s0, b0 = counts(state)
        path = [int(x) for x in cols[3].split(",")]
        for cut in path:
            state = flip(state, cut, edges)
        s1, b1 = counts(state)
        yield cols[0], (s0 - s1, b0 - b1, len(path))


def solve(per_case):
    """Minimize max(A, B/2) with C = 1 so that every case keeps at least one
    paying certificate. Exact: candidate optima are pairwise intersections of
    constraint boundaries plus each boundary's crossing with the objective
    kink A = B/2; feasibility of each candidate is checked directly."""
    alphabet = sorted(set(v for vs in per_case.values() for v in vs))
    lines = [(Fraction(a), Fraction(b), Fraction(c)) for a, b, c in alphabet]

    candidates = set()
    for (a1, b1, c1), (a2, b2, c2) in itertools.combinations(lines, 2):
        det = a1 * b2 - a2 * b1
        if det == 0:
            continue
        A = (c1 * b2 - c2 * b1) / det
        B = (a1 * c2 - a2 * c1) / det
        if A >= 0 and B >= 0:
            candidates.add((A, B))
    for a1, b1, c1 in lines:
        den = a1 / 2 + b1  # boundary meets A = B/2
        if den != 0:
            B = c1 / den
            A = B / 2
            if A >= 0 and B >= 0:
                candidates.add((A, B))

    case_vecs = list(per_case.values())

    def feasible(A, B):
        fa, fb = float(A), float(B)
        for vs in case_vecs:  # float prefilter with exact confirmation
            if not any(fa * a + fb * b >= c - 1e-9 for a, b, c in vs):
                return False
        for vs in case_vecs:
            if not any(Fraction(a) * A + Fraction(b) * B >= c for a, b, c in vs):
                return False
        return True

    for A, B in sorted(candidates, key=lambda p: max(p[0], p[1] / 2)):
        if feasible(A, B):
            return max(A, B / 2), A, B
    return None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cases")
    ap.add_argument("results", nargs="+")
    ap.add_argument("--vectors-out")
    ap.add_argument("--base", nargs=3, type=int, default=[18, 24, 11],
                    metavar=("A", "B", "C"))
    args = ap.parse_args()

    cases = parse_cases(args.cases)
    A0, B0, C0 = args.base

    per_case_union = {}
    for path in args.results:
        per_file = {}
        vec_cases = {}
        for cid, vec in replay(cases, path):
            per_file[cid] = {vec}
            per_case_union.setdefault(cid, set()).add(vec)
            vec_cases.setdefault(vec, []).append(cid)

        print(f"== {path}")
        print(f"   certificates: {len(per_file)}, distinct vectors: {len(vec_cases)}")
        violating = {v: ids for v, ids in vec_cases.items()
                     if A0 * v[0] + B0 * v[1] - C0 * v[2] < 0}
        if violating:
            print(f"   VIOLATE base {A0}/{B0}/{C0}: {sorted(violating)}")
        tight = sorted(((v, len(ids)) for v, ids in vec_cases.items()
                        if A0 * v[0] + B0 * v[1] - C0 * v[2] == 0),
                       key=lambda x: -x[1])
        print(f"   tight at {A0}/{B0}/{C0}: {sum(n for _, n in tight)} cases "
              f"across {len(tight)} vectors")
        best = solve(per_file)
        if best is None:
            print("   LP: no candidate optimum found")
        else:
            t, A, B = best
            print(f"   LP optimum: t = {t} = {float(t):.6f} at A={A}, B={B}, C=1")
            binding = sorted(
                ((v, len(vec_cases[v])) for v in vec_cases
                 if Fraction(v[0]) * A + Fraction(v[1]) * B == Fraction(v[2])),
                key=lambda x: -x[1])
            print(f"   binding: {len(binding)} vectors, "
                  f"{sum(n for _, n in binding)} cases")
            for v, n in binding:
                print(f"     dS={v[0]:+d} dB={v[1]:+d} d={v[2]:2d} "
                      f"cases={n} example={vec_cases[v][0]}")

        if args.vectors_out and path == args.results[0]:
            with open(args.vectors_out, "w") as out:
                out.write("dS\tdB\td\tcases\ttight_at_base\texample\n")
                for v in sorted(vec_cases, key=lambda v: (v[2], -v[0], -v[1])):
                    ids = vec_cases[v]
                    is_tight = int(A0 * v[0] + B0 * v[1] - C0 * v[2] == 0)
                    out.write(f"{v[0]}\t{v[1]}\t{v[2]}\t{len(ids)}"
                              f"\t{is_tight}\t{ids[0]}\n")
            print(f"   vectors written to {args.vectors_out}")

    if len(args.results) > 1:
        print(f"== union of {len(args.results)} results files "
              f"({len(per_case_union)} cases, disjunctive coverage)")
        best = solve(per_case_union)
        if best is None:
            print("   LP: no candidate optimum found")
        else:
            t, A, B = best
            print(f"   LP optimum: t = {t} = {float(t):.6f} at A={A}, B={B}, C=1")
    return 0


if __name__ == "__main__":
    sys.exit(main())
