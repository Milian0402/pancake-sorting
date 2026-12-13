#!/usr/bin/env python3
"""Verify the all-size controller bisimulation for long-block contraction.

Only ``proof/LongBlockTraceValidity.lean`` supplies arbitrary-size theorem
evidence. ``verify_long_block_normalization`` is consumed strictly as a finite
archive/interface regression and is required to withhold theorem permission.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import subprocess
from pathlib import Path
from typing import Sequence

from verify_long_block_normalization import (
    bond,
    cycle_bonds,
    maximal_runs,
    potential,
    remove_atom,
    verify as verify_finite_interface,
)


FORMAL_SOURCE = "proof/LongBlockTraceValidity.lean"
FORMAL_SOURCES = (
    "proof/LongBlockControllerBisimulation.lean",
    FORMAL_SOURCE,
)


def formal_proof(root: Path) -> dict[str, object]:
    sources = [root / relative for relative in FORMAL_SOURCES]
    source_text = "\n".join(source.read_text(encoding="utf-8") for source in sources)
    for forbidden in ("axiom ", "sorry", "admit"):
        if forbidden in source_text:
            raise AssertionError(
                f"formal long-block proof contains forbidden placeholder: {forbidden!r}"
            )
    theorems = [
        "quotient_reverse",
        "full_reverse",
        "quotient_merge",
        "full_merge",
        "quotient_boundary_bits",
        "full_boundary_bits",
        "quotient_reset",
        "full_reset",
        "quotient_trace",
        "full_trace",
        "component_weight_identity",
        "state_potential_identity",
        "merge_valid",
        "flip_valid",
        "coalesce_valid",
        "reset_valid",
        "step_valid",
        "trace_valid",
        "trace_potential_identity",
        "run_spec_valid",
        "contracted_run_spec_valid",
        "recursive_initial_state_valid",
        "recursive_contraction_initial_valid",
        "recursive_contraction_trace_valid",
        "recursive_contraction_trace_potential_identity",
        "recursive_contraction_size_rank_strict",
        "size_rank_strict",
    ]
    trace_text = (root / FORMAL_SOURCE).read_text(encoding="utf-8")
    missing = [name for name in theorems if f"theorem {name}" not in trace_text]
    if missing:
        raise AssertionError(f"formal long-block declarations are missing: {missing}")
    for source in sources:
        result = subprocess.run(
            ["lean", str(source)],
            cwd=root,
            text=True,
            capture_output=True,
            check=False,
        )
        if result.returncode != 0:
            raise AssertionError(
                f"Lean rejected {source.relative_to(root)}:\n"
                + result.stdout
                + result.stderr
            )
    return {
        "status": "verified",
        "source": FORMAL_SOURCE,
        "sources": [str(source.relative_to(root)) for source in sources],
        "sha256": hashlib.sha256((root / FORMAL_SOURCE).read_bytes()).hexdigest(),
        "source_sha256": {
            str(source.relative_to(root)): hashlib.sha256(source.read_bytes()).hexdigest()
            for source in sources
        },
        "toolchain": subprocess.run(
            ["lean", "--version"],
            cwd=root,
            text=True,
            capture_output=True,
            check=True,
        ).stdout.strip(),
        "theorems": theorems,
    }


def external_ports(run: Sequence[int]) -> tuple[int, int]:
    if not run:
        raise AssertionError("a committed run cannot be empty")
    return run[0], run[-1]


def contracted_target(
    order: Sequence[int], atom: int
) -> frozenset[tuple[int, int]]:
    return cycle_bonds(remove_atom(order, atom))


def verify_target_boundary_identity(maximum_n: int = 8) -> dict[str, int]:
    """Instantiate the abstract theorem on concrete maximal-run states.

    The Lean theorem quantifies over arbitrary nonempty spectator runs and one
    marked quotient block of size at least two. This finite regression checks
    that the concrete pancake-cycle encoding supplied to that theorem has
    precisely those fields and unchanged external target-boundary decisions.
    It is not used as a substitute for the universal Lean theorem.
    """

    if not 4 <= maximum_n <= 10:
        raise AssertionError("maximum_n must lie in [4,10]")
    cycles = contractions = port_checks = boundary_checks = 0
    spectator_validity_checks = marked_validity_checks = 0
    for size in range(4, maximum_n + 1):
        order = tuple(range(size))
        full_target = cycle_bonds(order)
        for stack in itertools.permutations(order):
            runs = maximal_runs(stack, full_target)
            if any(len(run) < 1 for run in runs):
                raise AssertionError("maximal-run decomposition created an empty run")
            for run_index, run in enumerate(runs):
                if len(run) < 3:
                    continue
                atom = run[1]
                quotient_order = remove_atom(order, atom)
                quotient_target = contracted_target(order, atom)
                quotient_stack = remove_atom(stack, atom)
                quotient_runs = maximal_runs(quotient_stack, quotient_target)
                full_without = tuple(
                    tuple(value for value in item if value != atom)
                    for item in runs
                )
                full_without = tuple(item for item in full_without if item)
                if full_without != quotient_runs:
                    raise AssertionError(
                        "target-derived maximal reset differs after contraction"
                    )
                if len(full_without) != len(runs):
                    raise AssertionError("internal contraction removed a run")
                if any(len(item) < 1 for item in quotient_runs):
                    raise AssertionError("a spectator quotient run became empty")
                if len(quotient_runs[run_index]) < 2:
                    raise AssertionError(
                        "contracted physical long run is not a quotient block"
                    )
                spectator_validity_checks += len(quotient_runs) - 1
                marked_validity_checks += 1

                if external_ports(runs[run_index]) != external_ports(
                    quotient_runs[run_index]
                ):
                    raise AssertionError("distinguished external ports changed")
                if potential(runs) != potential(quotient_runs):
                    raise AssertionError("singleton/block potential changed")
                port_checks += 1

                for boundary in range(len(runs) - 1):
                    full_pair = (
                        runs[boundary][-1],
                        runs[boundary + 1][0],
                    )
                    quotient_pair = (
                        quotient_runs[boundary][-1],
                        quotient_runs[boundary + 1][0],
                    )
                    if full_pair != quotient_pair:
                        raise AssertionError("a spectator boundary port changed")
                    if (
                        bond(*full_pair) in full_target
                    ) != (
                        bond(*quotient_pair) in quotient_target
                    ):
                        raise AssertionError(
                            "full and quotient commit-all decisions differ"
                        )
                    boundary_checks += 1
                contractions += 1
        cycles += 1
    if contractions == 0 or boundary_checks == 0:
        raise AssertionError("target-boundary regression is empty")
    if marked_validity_checks != contractions:
        raise AssertionError("not every contraction instantiated marked validity")
    return {
        "maximum_n": maximum_n,
        "target_cycles": cycles,
        "internal_contractions": contractions,
        "external_port_checks": port_checks,
        "target_boundary_checks": boundary_checks,
        "spectator_validity_checks": spectator_validity_checks,
        "marked_validity_checks": marked_validity_checks,
    }


def verify(certificate: Path, maximum_n: int = 7) -> dict[str, object]:
    root = Path(__file__).resolve().parents[1]
    finite = verify_finite_interface(certificate, maximum_n)
    if finite.get("status") != "verified":
        raise AssertionError("finite long-block interface did not verify")
    if finite.get("schema") != "long-block-normalization-finite-interface-v3":
        raise AssertionError("unexpected finite long-block interface schema")
    finite_scope = finite.get("finite_scope")
    if not isinstance(finite_scope, dict):
        raise AssertionError("finite long-block scope is missing")
    for field in (
        "ordinary_runtime_available",
        "typed_route_isolated",
        "star_support_is_fusion",
        "star_support_minimum_atoms_three",
        "small_instance_regression_only",
    ):
        if finite_scope.get(field) is not True:
            raise AssertionError(f"finite long-block field is false: {field}")
    if finite_scope.get("record_theorem_use_permitted") is not False:
        raise AssertionError("finite regression improperly claimed theorem permission")
    if finite.get("all_size_proof_source") is not None:
        raise AssertionError("finite interface retained a superseded formal source")

    target = verify_target_boundary_identity(min(maximum_n + 1, 8))
    formal = formal_proof(root)
    theorem_names = set(formal["theorems"])
    required_formal = {
        "recursive_contraction_initial_valid",
        "recursive_contraction_trace_valid",
        "recursive_contraction_trace_potential_identity",
        "recursive_contraction_size_rank_strict",
    }
    if not required_formal <= theorem_names:
        raise AssertionError("trace-validity theorem manifest is incomplete")
    if int(target["marked_validity_checks"]) <= 0:
        raise AssertionError("concrete recursive initial states were not exercised")

    return {
        "schema": "long-block-controller-bisimulation-v3",
        "status": "verified",
        "finite_interface": finite,
        "target_boundary_instantiation": target,
        "formal_controller_bisimulation": formal,
        "simulation_relation": (
            "quotient and full states have the same ordered committed runs and "
            "the same external ports; one distinguished quotient block stores "
            "one fewer internal atom"
        ),
        "initial_state_instantiation": {
            "spectators": (
                "arbitrary nonempty maximal runs become RunSpec components with "
                "hiddenAtoms = 0 and positive quotient size"
            ),
            "distinguished": (
                "a physical run of length at least three loses one internal "
                "atom, leaving quotientSize at least two and hiddenAtoms = 1"
            ),
            "formal_theorem": "recursive_contraction_initial_valid",
            "trace_theorem": (
                "recursive_contraction_trace_potential_identity"
            ),
        },
        "proof_scope": {
            "external_ports_preserved": True,
            "target_derived_reset_bits_equal": True,
            "component_boundary_flips_lifted": True,
            "commit_all_resets_lifted": True,
            "arbitrary_mixed_traces_lifted": True,
            "recursive_initial_state_valid": True,
            "trace_validity_preserved": True,
            "singleton_block_potential_preserved": True,
            "recursive_size_rank_strict": True,
            "record_theorem_use_permitted": True,
        },
    }


def main() -> int:
    root = Path(__file__).resolve().parents[1]
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--certificate",
        type=Path,
        default=root / "data/published_18_11_certificate.txt.gz",
    )
    parser.add_argument("--maximum-n", type=int, default=7)
    parser.add_argument("--json-out", type=Path)
    args = parser.parse_args()
    report = verify(args.certificate, args.maximum_n)
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    print(rendered, end="")
    if args.json_out is not None:
        args.json_out.write_text(rendered, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
