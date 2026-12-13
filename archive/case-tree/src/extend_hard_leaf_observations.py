#!/usr/bin/env python3
"""Generate second-observation closures for the two hard 8-8c leaves.

The finite-replacement layer left exactly two deficient source leaves open:
``8-8c-a`` and ``8-8c-n``.  Their best first observations leave the stubborn
children ``8-8c-a@8@5``, ``8-8c-a@8@9`` and ``8-8c-n@7@9``, each of which an
exhaustive breadth-first sweep (src/record_case_search.cpp, byte-compatible
with verify_gap_end_certificates.verify_path) proves has no paying word
through depth eight at weights (1799, 2395, 1100).

This generator expands each stubborn child at every free endpoint with the
replacement verifier's own independent expansion, searches every grandchild
with the exhaustive sweep, and emits the second-observation manifest, case
and path rows for the endpoints whose grandchildren all close.  The emitted
rows are consumed and independently re-verified by
verify_record_source_replacements.choose_second_observation; nothing in this
file is trusted by the proof.

Usage:
    python3 src/extend_hard_leaf_observations.py --searcher ./record_case_search \
        --json-out /tmp/hard_leaf_closures.json
"""
from __future__ import annotations

import argparse
import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from cyclic_cases import Case, canonical, format_edges, format_tokens, validate  # noqa: E402
from verify_gap_end_certificates import load_cases, verify_path  # noqa: E402
from verify_record_source_replacements import (  # noqa: E402
    independent_expand_at,
    independent_free_endpoints,
)

A, B, C = 1799, 2395, 1100
STUBBORN = ("8-8c-a@8@5", "8-8c-a@8@9", "8-8c-n@7@9")
PREFERRED_ENDPOINT = {
    "8-8c-a@8@5": 8,
    "8-8c-a@8@9": 10,
    "8-8c-n@7@9": 2,
    "8-8c-a@8@9@10@9": None,
    "8-8c-n@7@9@2@1": None,
}


def crack(searcher: Path, case: Case, cap_millions: int) -> dict:
    out = subprocess.run(
        [
            str(searcher),
            format_tokens(case.tokens),
            format_edges(case.edges),
            str(cap_millions),
            "--best-first",
        ],
        capture_output=True,
        text=True,
        check=True,
    )
    return json.loads(out.stdout)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--searcher", type=Path, required=True)
    parser.add_argument("--cap-millions", type=int, default=64)
    parser.add_argument("--json-out", type=Path, default=None)
    parser.add_argument("--only", nargs="*", default=None)
    args = parser.parse_args()
    targets = tuple(args.only) if args.only else STUBBORN

    stored: dict[str, object] = {}
    for table in (
        "record_source_observation_cases.tsv",
        "record_source_second_observation_cases.tsv",
    ):
        stored.update(load_cases(ROOT / "data" / table))

    manifest_rows: list[dict] = []
    case_rows: list[tuple[str, str, str]] = []
    path_rows: list[tuple[str, str, int, str, int, str, float]] = []
    summary: dict[str, object] = {}

    for parent_id in targets:
        row = stored[parent_id]
        probe = canonical(Case(row.tokens, row.edges, False))
        validate(probe)
        leaf = parent_id.split("@")[0]
        endpoints_payload = []
        closing_endpoint = None
        per_endpoint_results: dict[int, list[dict]] = {}

        ordered = list(independent_free_endpoints(probe))
        preferred = PREFERRED_ENDPOINT.get(parent_id)
        if preferred in ordered:
            # only the preferred endpoint is searched; the manifest still
            # lists every endpoint's children, and the chooser needs only one
            # fully-witnessed endpoint
            ordered = [preferred]
        for endpoint in ordered:
            if closing_endpoint is not None:
                break
            children = independent_expand_at(probe, endpoint)
            results = []
            for index, child in enumerate(children):
                if child.cycle:
                    results.append({"index": index, "status": "terminal"})
                    continue
                found = crack(args.searcher, child, args.cap_millions)
                found["index"] = index
                if found["status"] == "pass":
                    replay = verify_path(
                        child.tokens,
                        child.edges,
                        found["path"],
                        singleton_weight=A,
                        block_weight=B,
                        end_credit=0,
                        flip_cost=C,
                    )
                    if replay.slack != found["slack"] or replay.slack < 0:
                        raise AssertionError(
                            f"{parent_id}@{endpoint}@{index}: replay mismatch"
                        )
                else:
                    results.append(found)
                    print(
                        f"   {parent_id}@{endpoint}@{index}: {found['status']}"
                        f" (generated {found.get('generated')})",
                        flush=True,
                    )
                    continue
                results.append(found)
                print(
                    f"   {parent_id}@{endpoint}@{index}: pass depth"
                    f" {found['depth']} slack {found['slack']}",
                    flush=True,
                )
            per_endpoint_results[endpoint] = results
            if len(results) == len(children) and all(
                r["status"] == "pass" for r in results
            ):
                closing_endpoint = endpoint

        if closing_endpoint is None:
            summary[parent_id] = {
                "closed": False,
                "endpoints": {
                    str(e): [r["status"] for r in rs]
                    for e, rs in per_endpoint_results.items()
                },
            }
            # still emit manifest, cases and any found pass rows: a child that
            # resists direct search can be closed by its own nested
            # observation entry, and the chooser recursion composes them

        # manifest needs every free endpoint with its complete child list;
        # path witnesses are only consumed for the closing endpoint
        for endpoint in independent_free_endpoints(probe):
            children = independent_expand_at(probe, endpoint)
            names = [f"{parent_id}@{endpoint}@{i}" for i in range(len(children))]
            terminal = [i for i, child in enumerate(children) if child.cycle]
            endpoints_payload.append(
                {"endpoint": endpoint, "children": names, "terminal": terminal}
            )
            results = per_endpoint_results.get(endpoint, [])
            for i, child in enumerate(children):
                case_rows.append(
                    (names[i], format_tokens(child.tokens), format_edges(child.edges))
                )
                result = results[i] if i < len(results) else {"status": "unsearched"}
                if result["status"] == "pass":
                    path_rows.append(
                        (
                            names[i],
                            "pass",
                            result["depth"],
                            ",".join(map(str, result["path"])),
                            result["generated"],
                            "best-first",
                            0.0,
                        )
                    )
                else:
                    path_rows.append(
                        (names[i], "unresolved", 0, "", result.get("generated", 0),
                         "none", 0.0)
                    )
        manifest_rows.append(
            {"parent": parent_id, "leaf": leaf, "endpoints": endpoints_payload}
        )
        if closing_endpoint is not None:
            summary[parent_id] = {
                "closed": True,
                "closing_endpoint": closing_endpoint,
            }

    report = {
        "summary": summary,
        "manifest_rows": manifest_rows,
        "case_rows": case_rows,
        "path_rows": path_rows,
    }
    rendered = json.dumps(report, indent=1)
    if args.json_out:
        args.json_out.write_text(rendered)
    print(json.dumps(summary, indent=1))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
