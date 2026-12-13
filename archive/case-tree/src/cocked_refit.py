#!/usr/bin/env python3
"""Phase 1a: re-account the champions' tree with the cocked-pair feature.

A cocked pair is two positionally adjacent objects whose TOP-end values
are target-adjacent: one prefix flip ending at the upper object merges
them (the parking-chain firing move, data/swing13_trace.txt). C(state)
counts them. Pessimistic handling mirrors combined_refit.end_t_bounds:
credit claimed uses C_min (both top ends named and consecutive, no gap
between), credit conceded uses C_max (gaps may be empty, anonymous ends
may be adjacent). Per leaf dC = C_min(final) - C_max(initial).

The LP: over the record zone, is there (a, b, c, p >= 0) with
    a(-dS) + b(-dB) + p dC >= c f
for every leaf (best of their sequence or our verified replacement)?
Feasible = the record re-proven by re-bookkeeping alone (triple-check
before believing). Expected infeasible: then the binding leaves' dC
pattern is the invariant a new tree must maintain.
"""

from __future__ import annotations

import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from verify_published_certificate import parse_certificate, read_certificate


def objects(state: str) -> list[str]:
    return [o for o in state.replace("|", " ").split() if o]


def top_letter(obj: str) -> str | None:
    return obj[0] if obj and obj[0].isupper() else None


def adjacent_letters(x: str | None, y: str | None) -> bool | None:
    """True/False when certain, None when unknowable (anonymous end)."""
    if x is None or y is None:
        return None
    return abs(ord(x) - ord(y)) == 1


def cocked_bounds(state: str) -> tuple[int, int]:
    objs = objects(state)
    c_min = c_max = 0
    for i in range(len(objs) - 1):
        upper, lower = objs[i], objs[i + 1]
        if upper == "_":
            continue
        gap_between = lower == "_"
        if gap_between:
            if i + 2 >= len(objs):
                continue
            lower = objs[i + 2]
            if lower == "_":
                continue
        certain = adjacent_letters(top_letter(upper), top_letter(lower))
        if certain and not gap_between:
            c_min += 1
        if certain or certain is None:
            c_max += 1
    return c_min, c_max


def main() -> None:
    text = read_certificate(
        Path("data/published_18_11_certificate.txt.gz")).decode()
    cases = parse_certificate(text)

    from pilot_leaf_search import flip_at, contract
    by_name = {c.name: c for c in cases}
    replacements = {}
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
                ds += dds
                db += ddb
                flips += 1
            final = " ".join(objs)
            replacements[name] = (db, ds, flips, final)

    rows = []
    for case in cases:
        options = [(case.delta_blocks, case.delta_singletons, case.flips,
                    case.states[-1])]
        if case.name in replacements:
            options.append(replacements[case.name])
        per_option = []
        c_init = cocked_bounds(case.states[0])[1]  # conceded: C_max
        for db, ds, f, final in options:
            dc = cocked_bounds(final)[0] - c_init   # claimed: C_min
            per_option.append((db, ds, f, dc))
        rows.append((case.name, per_option))

    record = Fraction(18, 11)
    best = None
    autopsy = None
    for a in range(9, 41):
        for b in range(a, 2 * a + 1):
            for c in range(5, 25):
                ratio = max(Fraction(a, c), Fraction(b, 2 * c))
                if not (Fraction(3, 2) < ratio < record):
                    continue
                lo, hi = Fraction(0), None
                blockers = []
                for name, options in rows:
                    opt_lo, opt_hi = None, None
                    for db, ds, f, dc in options:
                        base = a * (-ds) + b * (-db) - c * f
                        if base >= 0 and dc >= 0:
                            opt_lo, opt_hi = Fraction(0), None
                            break
                        if dc > 0:
                            need = Fraction(-base, dc) if base < 0 else Fraction(0)
                            cap = None
                        elif dc < 0:
                            if base < 0:
                                continue  # this option cannot work
                            need = Fraction(0)
                            cap = Fraction(base, -dc)
                        else:
                            if base < 0:
                                continue
                            need, cap = Fraction(0), None
                        if opt_lo is None or need < opt_lo or (
                                need == opt_lo and (cap is None)):
                            opt_lo, opt_hi = need, cap
                    if opt_lo is None:
                        blockers.append((name, options))
                        lo = None
                        break
                    lo = max(lo, opt_lo)
                    if opt_hi is not None:
                        hi = opt_hi if hi is None else min(hi, opt_hi)
                    if hi is not None and lo > hi:
                        blockers.append((name, options))
                        lo = None
                        break
                if lo is not None and (hi is None or lo <= hi):
                    if best is None or ratio < best[0]:
                        best = (ratio, a, b, c, lo, hi)
                elif blockers and (autopsy is None or ratio < autopsy[0]):
                    autopsy = (ratio, a, b, c, blockers[:1])

    if best:
        ratio, a, b, c, lo, hi = best
        print(f"FEASIBLE: ratio {ratio} = {float(ratio):.5f} < 18/11 at "
              f"(a,b,c)=({a},{b},{c}), p in [{lo}, {hi}]")
        print("TRIPLE-CHECK BEFORE BELIEVING: independent recomputation "
              "required; too-good = my hole.")
    else:
        print("INFEASIBLE across the grid: the cocked-pair term cannot "
              "close the record zone on their tree plus the verified "
              f"{len(replacements)} replacements")
        if autopsy:
            ratio, a, b, c, blockers = autopsy
            print(f"nearest miss at ratio {ratio} ({a},{b},{c}); "
                  f"first blocking leaf: {blockers[0][0]} "
                  f"options {blockers[0][1]}")


if __name__ == "__main__":
    main()
