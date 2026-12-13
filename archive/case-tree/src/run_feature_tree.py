#!/usr/bin/env python3
"""Grow a cyclic symbolic tree using a soundly checked feature potential.

Candidate paths come from end_potential_exact. A path is accepted only after
verify_gap_end_certificates proves it for every relevant filling of every
symbolic gap. Rejected candidates remain on the frontier and are expanded like
ordinary unresolved cases.

This driver is a proof harness, not a theorem flag. It returns nonzero while a
frontier remains unless --allow-open is supplied. The output directory contains
all cases, candidate paths, verified slacks, parent-child edges, and a summary.
"""

from __future__ import annotations

import argparse
import csv
import json
import subprocess
from collections import defaultdict
from pathlib import Path

from cyclic_cases import Case, case_key, expand, is_terminal, roots, write_cases
from verify_gap_end_certificates import parse_path, verify_path


def run(command: list[str]) -> None:
    print("+", " ".join(command), flush=True)
    subprocess.run(command, check=True)


def load_results(path: Path) -> dict[str, dict[str, str]]:
    with path.open(newline="") as handle:
        return {row["id"]: row for row in csv.DictReader(handle, delimiter="\t")}


def write_verifications(path: Path, rows: list[dict[str, object]]) -> None:
    fields = [
        "id",
        "candidate_status",
        "verified_status",
        "slack",
        "min_delta_ends",
        "relevant_gaps",
        "reason",
    ]
    with path.open("w", newline="") as handle:
        handle.write("\t".join(fields) + "\n")
        for row in rows:
            values = [str(row.get(field, "")) for field in fields]
            handle.write("\t".join(values).rstrip("\t") + "\n")


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", default="feature-tree")
    parser.add_argument("--search", default="./end_potential_exact")
    parser.add_argument("--rounds", type=int, default=4)
    parser.add_argument("--threads", type=int, default=0)
    parser.add_argument("--nodes", type=int, default=100_000_000)
    parser.add_argument("--singleton", type=int, default=13)
    parser.add_argument("--block", type=int, default=26)
    parser.add_argument("--end-credit", type=int, default=2)
    parser.add_argument("--flip-cost", type=int, default=8)
    parser.add_argument("--allow-open", action="store_true")
    parser.add_argument(
        "--expect-frontier",
        type=int,
        help="fail if the final open frontier differs from this regression value",
    )
    args = parser.parse_args()

    output = Path(args.out)
    output.mkdir(parents=True, exist_ok=True)
    edge_path = output / "proof_edges.tsv"
    edge_path.write_text("parent\tchild\n")

    frontier: dict[Case, set[str]] = {case: {"root"} for case in roots()}
    rounds: list[dict[str, int]] = []

    for round_index in range(args.rounds + 1):
        ordered = sorted(frontier, key=case_key)
        identifiers = {
            case: f"r{round_index}c{index}" for index, case in enumerate(ordered)
        }
        all_cases_path = output / f"round_{round_index}.tsv"
        write_cases(
            all_cases_path,
            (
                (identifiers[case], ",".join(sorted(frontier[case])), case)
                for case in ordered
            ),
        )

        terminal = {case for case in ordered if is_terminal(case)}
        searchable = [case for case in ordered if case not in terminal]
        search_cases_path = output / f"round_{round_index}_search.tsv"
        write_cases(
            search_cases_path,
            ((identifiers[case], "", case) for case in searchable),
        )
        results_path = output / f"round_{round_index}_candidates.tsv"

        if searchable:
            command = [
                args.search,
                str(search_cases_path),
                str(results_path),
                "--singleton",
                str(args.singleton),
                "--block",
                str(args.block),
                "--end-credit",
                str(args.end_credit),
                "--flip-cost",
                str(args.flip_cost),
                "--nodes",
                str(args.nodes),
            ]
            if args.threads > 0:
                command += ["--threads", str(args.threads)]
            run(command)
            candidates = load_results(results_path)
        else:
            results_path.write_text(
                "id\tstatus\tdepth\tpath\tgenerated\tstates\tstage\tseconds\n"
            )
            candidates = {}

        verified: set[Case] = set()
        unresolved: list[Case] = []
        invalid_candidates = 0
        budget_limited = 0
        verification_rows: list[dict[str, object]] = []

        for case in searchable:
            case_id = identifiers[case]
            row = candidates[case_id]
            candidate_status = row["status"]
            detail: dict[str, object] = {
                "id": case_id,
                "candidate_status": candidate_status,
                "verified_status": "unresolved",
                "slack": "",
                "min_delta_ends": "",
                "relevant_gaps": "",
                "reason": "",
            }

            if candidate_status == "pass":
                try:
                    path = parse_path(row["path"])
                    if len(path) != int(row["depth"]):
                        raise ValueError("declared depth disagrees with path")
                    result = verify_path(
                        case.tokens,
                        case.edges,
                        path,
                        singleton_weight=args.singleton,
                        block_weight=args.block,
                        end_credit=args.end_credit,
                        flip_cost=args.flip_cost,
                    )
                    detail.update(
                        {
                            "slack": result.slack,
                            "min_delta_ends": result.min_delta_ends,
                            "relevant_gaps": result.relevant_gaps,
                        }
                    )
                    if result.slack >= 0:
                        detail["verified_status"] = "pass"
                        verified.add(case)
                    else:
                        invalid_candidates += 1
                        detail["reason"] = "negative worst-case gap slack"
                        unresolved.append(case)
                except Exception as error:
                    invalid_candidates += 1
                    detail["reason"] = str(error)
                    unresolved.append(case)
            else:
                if candidate_status == "budget":
                    budget_limited += 1
                detail["reason"] = candidate_status
                unresolved.append(case)
            verification_rows.append(detail)

        write_verifications(
            output / f"round_{round_index}_verified.tsv", verification_rows
        )

        stalled_cycles = sum(case.cycle for case in unresolved)
        summary_row = {
            "round": round_index,
            "frontier": len(ordered),
            "terminal": len(terminal),
            "verified": len(verified),
            "unresolved": len(unresolved),
            "invalid_candidates": invalid_candidates,
            "budget_limited": budget_limited,
            "stalled_cycles": stalled_cycles,
        }
        rounds.append(summary_row)
        print(json.dumps(summary_row), flush=True)

        if not unresolved:
            frontier = {}
            break
        if round_index == args.rounds:
            frontier = {case: frontier[case] for case in unresolved}
            break

        next_frontier: dict[Case, set[str]] = defaultdict(set)
        for parent in unresolved:
            parent_id = identifiers[parent]
            children, endpoint = expand(parent)
            if endpoint is None:
                # A nonterminal closed target cycle cannot be refined by target
                # adjacency. Keep it as an explicit open obligation.
                next_frontier[parent].add(parent_id)
                continue
            for child in children:
                next_frontier[child].add(parent_id)

        next_ordered = sorted(next_frontier, key=case_key)
        next_ids = {
            case: f"r{round_index + 1}c{index}"
            for index, case in enumerate(next_ordered)
        }
        with edge_path.open("a") as handle:
            for child in next_ordered:
                for parent_id in sorted(next_frontier[child]):
                    handle.write(f"{parent_id}\t{next_ids[child]}\n")
        frontier = dict(next_frontier)

    closed = not frontier
    report = {
        "potential": {
            "singleton": args.singleton,
            "block": args.block,
            "end_credit": args.end_credit,
            "flip_cost": args.flip_cost,
        },
        "closed": closed,
        "remaining_frontier": len(frontier),
        "rounds": rounds,
    }
    (output / "summary.json").write_text(json.dumps(report, indent=2) + "\n")

    markdown = [
        "# Sound feature-potential tree",
        "",
        f"Closed: **{closed}**",
        f"Remaining frontier: **{len(frontier)}**",
        "",
        "| round | frontier | terminal | verified | unresolved | invalid candidates | budget | stalled cycles |",
        "| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]
    for row in rounds:
        markdown.append(
            f"| {row['round']} | {row['frontier']} | {row['terminal']} | "
            f"{row['verified']} | {row['unresolved']} | "
            f"{row['invalid_candidates']} | {row['budget_limited']} | "
            f"{row['stalled_cycles']} |"
        )
    (output / "SUMMARY.md").write_text("\n".join(markdown) + "\n")

    if args.expect_frontier is not None and len(frontier) != args.expect_frontier:
        print(
            f"expected final frontier {args.expect_frontier}, got {len(frontier)}"
        )
        return 1
    if closed or args.allow_open:
        return 0
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
