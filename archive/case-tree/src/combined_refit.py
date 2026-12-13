#!/usr/bin/env python3
"""The cheapest decisive test: re-account the champions' tree.

One optimization over their 2,296 leaves as data: per leaf, the best of
{their sequence, our verified replacement (at least 74 leaves)}; features S, B plus
an end-occupancy credit T (the repository's proven admissible feature:
stack ends occupied by blocks); free weights (a, b, c, tau) in the record
zone. Feasible system with max(a, b/2)/c < 18/11 and every leaf paying
= the record assembles by re-bookkeeping, pending the feature soundness
writeup and the coverage audit.

T handling is pessimistic per leaf: hidden `_` content at stack ends is
resolved against us independently in initial and final states
(delta_T_pess = T_min(final) - T_max(initial)); tau >= 0 only credits what
is certain. Pure accounting: no search, single process, trivial memory.
"""

from __future__ import annotations

import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from verify_published_certificate import parse_certificate, read_certificate


def end_t_bounds(state: str) -> tuple[int, int]:
    """(T_min, T_max) over hidden resolutions for one symbolic state."""
    objs = state.replace("|", " ").split()
    t_min = t_max = 0
    for end_obj in (objs[0], objs[-1]):
        if end_obj == "_":
            t_max += 1          # hidden content could end in a block
        elif "~" in end_obj:
            t_min += 1
            t_max += 1
    return t_min, t_max


def main() -> None:
    text = read_certificate(
        Path("data/published_18_11_certificate.txt.gz")).decode()
    cases = parse_certificate(text)

    from pilot_leaf_search import objects, flip_at, contract
    by_name = {c.name: c for c in cases}
    replacements: dict[str, tuple[int, int, int]] = {}
    import glob
    result_paths = glob.glob("data/wave1_*.tsv")
    result_paths += glob.glob("data/final_wave_out_*.tsv")
    for path in result_paths:
        for line in Path(path).read_text().splitlines():
            name, verdict, depth, cuts = line.split("\t")
            if verdict != "cracked":
                continue
            objs = objects(by_name[name].states[0])
            ds = db = flips = 0
            for cut in [int(x) for x in cuts.split(",") if x]:
                objs = flip_at(objs, cut)
                objs, dds, ddb = contract(objs)
                ds += dds; db += ddb; flips += 1
            replacements[name] = (db, ds, flips)

    rows = []
    for case in cases:
        options = [(case.delta_blocks, case.delta_singletons, case.flips)]
        if case.name in replacements:
            options.append(replacements[case.name])
        t_i = end_t_bounds(case.states[0])
        t_f = end_t_bounds(case.states[-1])
        dt_pess = t_f[0] - t_i[1]
        rows.append((options, dt_pess))

    record = Fraction(18, 11)
    best = None
    for a in range(9, 41):
        for b in range(a, 2 * a + 1):
            for c in range(5, 25):
                ratio = max(Fraction(a, c), Fraction(b, 2 * c))
                if not (Fraction(3, 2) < ratio < record):
                    continue
                for tau_n in range(0, 9):
                    tau = Fraction(tau_n, 4)
                    ok = True
                    for options, dt in rows:
                        if not any(
                            a * (-ds) + b * (-db) + tau * dt >= c * f
                            for db, ds, f in options
                        ):
                            ok = False
                            break
                    if ok:
                        if best is None or ratio < best[0]:
                            best = (ratio, a, b, c, tau)
    if best is None:
        print("INFEASIBLE across the grid: re-accounting with the T feature "
              "cannot close below 18/11 on their tree plus the verified "
              f"{len(replacements)} sequences")
    else:
        ratio, a, b, c, tau = best
        print(f"FEASIBLE: ratio {ratio} = {float(ratio):.5f} < 18/11 "
              f"at (a,b,c,tau)=({a},{b},{c},{tau})")
    print(f"record: {float(record):.5f}; leaves: {len(rows)}; "
          f"with replacements: {len(replacements)}")


if __name__ == "__main__":
    main()
