#!/usr/bin/env python3
"""Grow and search the cyclic-adjacency 13/8 symbolic proof tree.

The driver delegates paying-macro discovery to ``symbolic_fast`` and validates
all retained paths with the independent ``verify_certificates`` executable.
An optional exact A* fallback distinguishes complete symbolic rejection from a
heuristic budget miss. Every expansion edge is recorded, so ``frontier=0`` is a
replayable closure certificate rather than a search-only claim.
"""

from __future__ import annotations

import argparse
import csv
import json
import subprocess
from collections import defaultdict
from pathlib import Path

from cyclic_cases import Case, case_key, expand, is_terminal, roots, write_cases

RESULT_HEADER = "id\tstatus\tdepth\tpath\tgenerated\tstage\tseconds\n"


def run(command: list[str]) -> None:
    print("+", " ".join(command), flush=True)
    subprocess.run(command, check=True)


def parse_results(path: Path) -> dict[str, dict[str, str]]:
    with path.open() as handle:
        return {row["id"]: row for row in csv.DictReader(handle, delimiter="\t")}


def write_results(
    path: Path, ordered_ids: list[str], rows: dict[str, dict[str, str]]
) -> None:
    fields = ["id", "status", "depth", "path", "generated", "stage", "seconds"]
    with path.open("w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=fields, delimiter="\t")
        writer.writeheader()
        for case_id in ordered_ids:
            writer.writerow({field: rows[case_id].get(field, "") for field in fields})


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", default="cyclic-tree")
    parser.add_argument("--search", default="./symbolic_fast")
    parser.add_argument("--exact", default="", help="optional exact fallback executable")
    parser.add_argument("--verify", default="./verify_certificates")
    parser.add_argument("--rounds", type=int, default=8)
    parser.add_argument("--threads", type=int, default=0)
    parser.add_argument("--exact-nodes", type=int, default=100_000_000)
    parser.add_argument("--cheap", action="store_true", help="use a short heuristic sweep before exact search")
    parser.add_argument("--deep", action="store_true", help="use the larger heuristic proof-search budgets")
    args = parser.parse_args()

    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    frontier: dict[Case, set[str]] = {case: {"root"} for case in roots()}
    summary = []
    proof_edges = out / "proof_edges.tsv"
    proof_edges.write_text("parent\tchild\n")

    for round_index in range(args.rounds + 1):
        ordered = sorted(frontier, key=case_key)
        ids = {case: f"r{round_index}c{index}" for index, case in enumerate(ordered)}
        case_path = out / f"round_{round_index}.tsv"
        write_cases(
            case_path,
            ((ids[case], ",".join(sorted(frontier[case])), case) for case in ordered),
        )

        terminal = {case for case in ordered if is_terminal(case)}
        searchable = [case for case in ordered if case not in terminal]
        search_path = out / f"round_{round_index}_search.tsv"
        write_cases(search_path, ((ids[case], "", case) for case in searchable))
        result_path = out / f"round_{round_index}_results.tsv"

        if searchable:
            command = [args.search, str(search_path), str(result_path), "-A", "13", "-B", "18", "-C", "8"]
            if args.threads > 0:
                command += ["-j", str(args.threads)]
            if args.cheap and not args.deep:
                command += [
                    "-deepen", "5", "-deepen-nodes", "20000",
                    "-astar", "20", "-astar-nodes", "40000",
                    "-beam", "20", "-beam-width", "2000",
                    "-beam-variants", "1", "-safe-nodes", "0",
                ]
            if args.deep:
                command += [
                    "-deepen", "8", "-deepen-nodes", "2000000",
                    "-astar", "28", "-astar-nodes", "50000000",
                    "-astar-weight", "8",
                    "-beam", "28", "-beam-width", "30000",
                    "-safe", "13", "-safe-nodes", "100000000",
                ]
            run(command)
            results = parse_results(result_path)

            if args.exact:
                exact_cases = [
                    case for case in searchable
                    if results[ids[case]]["status"] != "pass"
                ]
                if exact_cases:
                    exact_case_path = out / f"round_{round_index}_exact_cases.tsv"
                    exact_result_path = out / f"round_{round_index}_exact_results.tsv"
                    write_cases(
                        exact_case_path,
                        ((ids[case], "", case) for case in exact_cases),
                    )
                    exact_command = [
                        args.exact, str(exact_case_path), str(exact_result_path),
                        "-A", "13", "-B", "18", "-C", "8",
                        "-nodes", str(args.exact_nodes),
                    ]
                    if args.threads > 0:
                        exact_command += ["-j", str(args.threads)]
                    run(exact_command)
                    results.update(parse_results(exact_result_path))
                    write_results(result_path, [ids[case] for case in searchable], results)

            run([args.verify, str(search_path), str(result_path), "13", "18", "8"])
        else:
            result_path.write_text(RESULT_HEADER)
            results = {}

        paying = {case for case in searchable if results[ids[case]]["status"] == "pass"}
        unresolved = [case for case in searchable if case not in paying]
        exact_rejections = sum(
            results[ids[case]]["status"] == "unresolved" for case in unresolved
        )
        budget_limited = sum(
            results[ids[case]]["status"] == "budget" for case in unresolved
        )
        stalled_cycles = sum(case.cycle for case in unresolved)
        row = {
            "round": round_index,
            "frontier": len(ordered),
            "terminal": len(terminal),
            "paying": len(paying),
            "unresolved": len(unresolved),
            "exact_rejections": exact_rejections,
            "budget_limited": budget_limited,
            "stalled_cycles": stalled_cycles,
        }
        summary.append(row)
        print(json.dumps(row), flush=True)

        if not unresolved:
            frontier = {}
            break
        if round_index == args.rounds:
            # Report only genuinely open leaves. Paying and terminal cases are
            # discharged and must not inflate the remaining frontier.
            frontier = {case: frontier[case] for case in unresolved}
            break

        next_frontier: dict[Case, set[str]] = defaultdict(set)
        edge_lines = []
        for parent in unresolved:
            parent_id = ids[parent]
            if parent.cycle:
                # A cycle marker means every target value is represented, but
                # several positional runs can remain. Such a case has no legal
                # endpoint expansion. It is an open proof obligation until a
                # paying macro is found, so carry it forward rather than
                # silently treating it as closed.
                next_frontier[parent].add(parent_id)
                continue
            children, endpoint = expand(parent)
            if endpoint is None:
                raise RuntimeError(
                    f"unresolved nonterminal case {parent_id} has no sound expansion"
                )
            for child in children:
                next_frontier[child].add(parent_id)
        next_ordered = sorted(next_frontier, key=case_key)
        next_ids = {case: f"r{round_index + 1}c{index}" for index, case in enumerate(next_ordered)}
        for child in next_ordered:
            for parent_id in sorted(next_frontier[child]):
                edge_lines.append(f"{parent_id}\t{next_ids[child]}\n")
        with proof_edges.open("a") as handle:
            handle.writelines(edge_lines)
        frontier = dict(next_frontier)

    closed = not frontier
    report = {
        "weights": {"singleton": 13, "block": 18, "flip": 8},
        "coefficient": "13/8",
        "closed": closed,
        "rounds": summary,
        "remaining_frontier": len(frontier),
    }
    (out / "summary.json").write_text(json.dumps(report, indent=2) + "\n")
    lines = [
        "# Cyclic 13/8 proof search",
        "",
        f"Closed: **{closed}**",
        f"Remaining frontier: **{len(frontier)}**",
        "",
        "| round | frontier | terminal | paying | unresolved | exact rejects | budget | stalled cycles |",
        "| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]
    for row in summary:
        lines.append(
            f"| {row['round']} | {row['frontier']} | {row['terminal']} | "
            f"{row['paying']} | {row['unresolved']} | "
            f"{row['exact_rejections']} | {row['budget_limited']} | "
            f"{row['stalled_cycles']} |"
        )
    (out / "SUMMARY.md").write_text("\n".join(lines) + "\n")
    print(json.dumps(report, indent=2), flush=True)
    return 0 if closed else 1


if __name__ == "__main__":
    raise SystemExit(main())
