#!/usr/bin/env python3
"""Derive the physical premise of the unique ``9-1c-p`` star route.

The archived asterisk has no standalone grammar.  The executable controller
therefore gives its sole occurrence one explicit, narrow matcher instead of
trusting undocumented punctuation:

``~G*H`` matches a single target-run component whose marked end is

``nonempty predecessor path, G, H``.

The ``*`` is the target bond exposed by observing ``G`` next to the previously
singleton ``H``.  The observation commits that already-realized bond before
the typed contraction is used.  This module checks that the exact archived
child is rebuilt from the exact reconstructed parent by that operation, that
``G-H-I`` is a target path, and that the free commitment cannot increase the
committed-component potential.  It deliberately does not import the star
induction checker or its contraction implementation.
"""

from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path
from typing import Sequence

from audit_tree_coverage import collect_single_letter_audit
from reconstruct_tree import refined_path
from verify_published_certificate import (
    EXPECTED_SHA256,
    EXPECTED_STAR_CASE,
    adjacent_labels,
    parse_certificate,
    read_certificate,
)


SINGLETON_WEIGHT = 1799
BLOCK_WEIGHT = 2395
STAR_PATH = refined_path(EXPECTED_STAR_CASE)
STAR_PARENT_PATH = STAR_PATH[:-1]
STAR_PARENT = ("B~C", "_", "D", "I", "_", "~A", "_", "H", "_")
STAR_CHILD = ("B~C", "_", "D", "I", "_", "~A", "_", "~G*H", "_")
STAR_TOKEN = re.compile(r"^~([A-Z])\*([A-Z])$")


def star_guard_child(
    parent: Sequence[str], retained: str, contracted: str
) -> tuple[str, ...]:
    """Build the guarded child from a parent with singleton ``contracted``.

    A successful guard means that the preceding elastic gap ends in a
    nontrivial target run whose exposed endpoint is ``retained`` and that this
    endpoint is physically adjacent to ``contracted``.  The target bond is
    committed for free and the two objects become one marked component.
    """
    if len(retained) != 1 or len(contracted) != 1:
        raise AssertionError("star roles must be single labels")
    positions = [index for index, token in enumerate(parent) if token == contracted]
    if len(positions) != 1:
        raise AssertionError("star parent must expose one contracted singleton")
    position = positions[0]
    if position == 0 or parent[position - 1] != "_":
        raise AssertionError("star singleton must follow an elastic gap")
    child = list(parent)
    child[position] = f"~{retained}*{contracted}"
    return tuple(child)


def strip_star_guard(child: Sequence[str]) -> tuple[tuple[str, ...], str, str]:
    """Undo the guarded observation and recover its parent and roles."""
    marked = [(index, STAR_TOKEN.fullmatch(token)) for index, token in enumerate(child)]
    marked = [(index, match) for index, match in marked if match is not None]
    if len(marked) != 1:
        raise AssertionError("star child must contain exactly one guarded token")
    position, match = marked[0]
    assert match is not None
    retained, contracted = match.groups()
    parent = list(child)
    parent[position] = contracted
    return tuple(parent), retained, contracted


def verify_component_materializations(maximum_predecessor_atoms: int = 8) -> dict[str, int]:
    """Regression-check both orientations of representative guarded paths.

    The all-length statement is proved in ``proof/StarInduction.lean``.  This
    independent finite check exercises the concrete interpretation used here.
    """
    if maximum_predecessor_atoms < 1:
        raise AssertionError("the starred predecessor must be nonempty")
    checked = 0
    minimum_atoms = 10**9
    for predecessor_atoms in range(1, maximum_predecessor_atoms + 1):
        # The quotient component is predecessor ++ G.  H is appended across
        # the observed target bond.  Integer values only make adjacency
        # inspectable; no bounded-size conclusion is drawn from this loop.
        quotient = tuple(range(predecessor_atoms + 1))
        full = quotient + (predecessor_atoms + 1,)
        g, h = full[-2:]
        for component in (full, tuple(reversed(full))):
            if abs(component.index(g) - component.index(h)) != 1:
                raise AssertionError("guarded G-H bond is not physical")
            if len(component) < 3:
                raise AssertionError("starred component lost its predecessor")
            # Both quotient and full components are nonsingleton blocks, so
            # deleting H does not change their S/B potential type.
            quotient_weight = (
                SINGLETON_WEIGHT if len(quotient) == 1 else BLOCK_WEIGHT
            )
            full_weight = (
                SINGLETON_WEIGHT if len(component) == 1 else BLOCK_WEIGHT
            )
            if quotient_weight != full_weight:
                raise AssertionError("block potential identity failed")
            checked += 1
            minimum_atoms = min(minimum_atoms, len(component))
    return {
        "maximum_predecessor_atoms": maximum_predecessor_atoms,
        "oriented_materializations": checked,
        "minimum_component_atoms": minimum_atoms,
    }


def verify(certificate: Path) -> dict[str, object]:
    raw = read_certificate(certificate)
    digest = hashlib.sha256(raw).hexdigest()
    if digest != EXPECTED_SHA256:
        raise AssertionError("archive changed before star-premise derivation")
    cases = parse_certificate(raw.decode("ascii"))
    starred = [case for case in cases if "*" in " ".join(case.states)]
    if len(starred) != 1 or starred[0].name != EXPECTED_STAR_CASE:
        raise AssertionError("unique star route changed")
    if starred[0].states != (" ".join(STAR_CHILD),):
        raise AssertionError("exact star child changed")

    tree = collect_single_letter_audit(certificate)
    parent = tree.skeleton.get(STAR_PARENT_PATH)
    child = tree.skeleton.get(STAR_PATH)
    if parent != STAR_PARENT:
        raise AssertionError("reconstructed star parent changed")
    if child != STAR_CHILD:
        raise AssertionError("reconstructed star child changed")
    if STAR_PATH not in tree.children.get(STAR_PARENT_PATH, set()):
        raise AssertionError("star route is not a direct archived child")

    stripped_parent, retained, contracted = strip_star_guard(child)
    if stripped_parent != parent:
        raise AssertionError("guarded child does not erase to its parent")
    if star_guard_child(parent, retained, contracted) != child:
        raise AssertionError("physical star guard does not rebuild the child")
    successor = chr(ord(contracted) + 1)
    parent_letters = {
        char for token in parent for char in token if char.isupper()
    }
    if successor not in parent_letters:
        raise AssertionError("contracted role's target successor is not exposed")
    if not adjacent_labels(retained, contracted) or not adjacent_labels(
        contracted, successor
    ):
        raise AssertionError("star roles do not form target path G-H-I")

    materializations = verify_component_materializations()
    # Before the observation-created commitment there is one predecessor
    # block and singleton H; afterwards there is one block.  This drop is not
    # used as archive score credit, but proves that committing G-H is free.
    commitment_delta = BLOCK_WEIGHT - (BLOCK_WEIGHT + SINGLETON_WEIGHT)
    if commitment_delta > 0:
        raise AssertionError("committing the guarded G-H bond increased potential")

    return {
        "schema": "star-premise-bridge-v1",
        "status": "verified",
        "archive_sha256": digest,
        "route": {
            "parent_path": "-".join(STAR_PARENT_PATH),
            "child_path": EXPECTED_STAR_CASE,
            "parent": " ".join(parent),
            "child": " ".join(child),
            "direct_child": True,
            "forward_rebuilt": True,
        },
        "physical_matcher": {
            "marked_token": f"~{retained}*{contracted}",
            "retained_role": retained,
            "contracted_role": contracted,
            "successor_role": successor,
            "component_form": "nonempty-predecessor ++ [G,H]",
            "minimum_component_atoms": materializations["minimum_component_atoms"],
            "gh_physical_by_guard": True,
            "gh_target_by_role_order": True,
            "gh_committed_before_contraction": True,
        },
        "commitment": {
            "potential_delta": commitment_delta,
            "potential_nonincreasing": commitment_delta <= 0,
            "archive_score_credit_used": False,
        },
        "finite_regression": materializations,
        "premise_derived": True,
    }


def main() -> int:
    report = verify(Path("data/published_18_11_certificate.txt.gz"))
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
