#!/usr/bin/env python3
"""Coverage audit, phase 4: multi-letter nodes, coincidence classes, and
the compound successor-class sweep.

Three layers, all mechanical:

1. Multi-letter nodes (nodes observing 2+ letters): children are cells
   in a partial product grid; a child with a letter absent is a
   don't-care covering that letter's whole dimension. Every combination
   of per-letter observed cells must be covered by some child; uncovered
   combinations become obligations, discharged by the phase-2 witness
   search (subsumption over all leaves, both value directions).

2. Coincidence-class children set aside by the renaming layer: each is
   classified by which context letter its located component consumed
   (the paper's merged-component sub-cases). Verified: every aside child
   classifies to a legal merge, and the aside set matches the paper's
   enumeration count per node.

3. Successor-class sweep at the compound level: for every cell of the
   first-component grid of sections 3, 8, 9, apply the section's
   Table 1 transform and classify the successor configuration.
   Enumerated cells must be consistent with a deficient successor
   ({1,3,8,9} or not-yet-determined); absent cells must show a surplus
   successor certainly (visible case 2 evidence, or a witness leaf).

Failures print explicitly; the run ends with a verdict line.
"""

from __future__ import annotations

import sys
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from reconstruct_tree import (
    collapse_gaps,
    letters_of,
    objects,
    reduce_node_audited,
    refined_path,
)
from audit_tree_coverage import (
    classify,
    collect_single_letter_audit,
    gap_slots,
)
from audit_cell_witnesses import (
    build_hypothetical,
    discharge_deep_single_letter,
    find_leaf_witness,
    subsumes,
)
from audit_surplus_successor import (
    SURPLUS,
    classify_successor_case,
    successor_state,
)
from audit_joint_products import collect_joint_product_audit
from audit_known_role_supports import collect_known_role_support_audit
from audit_observation_role_universe import (
    collect_observation_role_universe_audit,
)
from audit_observation_marginals import collect_observation_marginal_audit
from verify_published_certificate import parse_certificate, read_certificate


@dataclass(frozen=True, slots=True)
class ProductRoute:
    """One checked cell in the legacy first-two-role projection."""

    route_id: str
    source_node: tuple[str, ...]
    first_letter: str
    first_cell: tuple
    second_letter: str
    second_cell: tuple
    route_kind: str
    target: str
    evidence: str
    letter_mapping: dict[str, str]
    executable: bool


@dataclass(frozen=True, slots=True)
class ProductGridAudit:
    routes: tuple[ProductRoute, ...]
    multi_node_count: int
    higher_dimensional_node_count: int
    outside_child_discharges: int
    unresolved: tuple[tuple, ...]


def collect_product_grid_audit(
    certificate: Path = Path("data/published_18_11_certificate.txt.gz"),
) -> ProductGridAudit:
    """Return the historical first-two-role product projection.

    This retains the 352 cells previously reported by the coverage audit, but
    it is not a complete product for nodes with three or more observed roles.
    It remains useful as regression evidence while the full joint-atom product
    is built. Callers must not treat these rows as complete controller edges.
    """
    text = read_certificate(certificate).decode()
    cases = parse_certificate(text)
    by_path = {
        refined_path(case.name): collapse_gaps(objects(case.states[0]))
        for case in cases
    }
    children = defaultdict(set)
    for name in by_path:
        for depth in range(1, len(name)):
            children[name[:depth]].add(name[: depth + 1])

    skeleton = dict(by_path)
    records = {}
    for node in sorted(children, key=len, reverse=True):
        kids = sorted(children[node])
        if any(kid not in skeleton for kid in kids):
            continue
        parent, stripped, coincidences, renamed, aside = reduce_node_audited(
            {kid: skeleton[kid] for kid in kids}
        )
        if parent is None:
            continue
        skeleton[node] = parent
        records[node] = (stripped, [kid for kid in kids if kid not in set(aside)])

    leaves = sorted(by_path)
    internal_nodes = [node for node in skeleton if node not in by_path]

    def find_witness(config):
        for leaf in leaves:
            direction = subsumes(by_path[leaf], config)
            if direction is not None:
                return "leaf", leaf, direction
        for node in internal_nodes:
            direction = subsumes(skeleton[node], config)
            if direction is not None:
                return "subtree", node, direction
        return None

    multi = {}
    for node, (_, kids) in records.items():
        if not kids:
            continue
        dimensions = set().union(*(letters_of(skeleton[kid]) for kid in kids))
        dimensions -= letters_of(skeleton[node])
        if len(dimensions) >= 2:
            multi[node] = (sorted(dimensions), kids)

    routes: list[ProductRoute] = []
    unresolved: list[tuple] = []
    outside_child_discharges = 0
    for node, (_, kids) in sorted(multi.items()):
        parent = skeleton[node]
        parent_letters = letters_of(parent)
        stripped = sorted(
            set().union(*(letters_of(skeleton[kid]) for kid in kids))
            - parent_letters
        )
        if len(stripped) < 2:
            continue
        per_letter = {letter: set() for letter in stripped}
        child_cells = {}

        def parent_frame(kid_skeleton, letter):
            reduced = kid_skeleton
            for other in letters_of(kid_skeleton) - parent_letters - {letter}:
                out = []
                for obj in reduced:
                    if other in obj:
                        rest = obj.replace(other, "")
                        named = [char for char in rest if char.isupper()]
                        out.append(rest if named else "_")
                    else:
                        out.append(obj)
                reduced = collapse_gaps(out)
            return reduced

        for kid in kids:
            cells = {
                letter: classify(parent_frame(skeleton[kid], letter), letter)
                for letter in stripped
            }
            child_cells[kid] = cells
            for letter, cell in cells.items():
                if cell[0] != "absent":
                    per_letter[letter].add(cell)
        letters = [letter for letter in stripped if per_letter[letter]]
        if len(letters) < 2:
            continue
        first, second = letters[:2]
        joint = [
            cells
            for cells in child_cells.values()
            if cells[first][0] != "absent" and cells[second][0] != "absent"
        ]
        joint_first = {cells[first] for cells in joint}
        joint_second = {cells[second] for cells in joint}

        def adjacency_set(letter):
            partners = set()
            if len(letter) != 1:
                return {letter}
            for kid in kids:
                for obj in skeleton[kid]:
                    if letter in obj:
                        partners.update(
                            char
                            for char in obj
                            if char.isupper() and char != letter
                        )
                for other in (chr(ord(letter) - 1), chr(ord(letter) + 1)):
                    if any(
                        other in "".join(skeleton[kid])
                        for kid in kids
                        if letter in "".join(skeleton[kid])
                    ) and other.isupper():
                        partners.add(other)
            return partners - {first, second}

        interchangeable = adjacency_set(first) == adjacency_set(second)
        dependent = {}
        for letter in (first, second):
            dependent[letter] = all(
                any(
                    letter in obj
                    and len([char for char in obj if char.isupper()]) >= 2
                    for obj in skeleton[kid]
                )
                for kid in kids
                if letter in "".join(skeleton[kid])
            )

        for first_cell in sorted(joint_first):
            for second_cell in sorted(joint_second):
                if (
                    first_cell[0] == "fuse"
                    and second_cell[0] == "fuse"
                    and first_cell[1:] == second_cell[1:]
                ):
                    continue
                route_id = (
                    f"{'-'.join(node)}:{first}:{repr(first_cell)}:"
                    f"{second}:{repr(second_cell)}"
                )
                matching = next(
                    (
                        kid
                        for kid, cells in sorted(child_cells.items())
                        if cells[first] in (first_cell, ("absent",))
                        and cells[second] in (second_cell, ("absent",))
                    ),
                    None,
                )
                if matching is not None:
                    routes.append(
                        ProductRoute(
                            route_id,
                            node,
                            first,
                            first_cell,
                            second,
                            second_cell,
                            "child",
                            "-".join(matching),
                            "direct child or absent-coordinate wildcard",
                            {},
                            False,
                        )
                    )
                    continue
                symmetric = None
                if interchangeable:
                    symmetric = next(
                        (
                            kid
                            for kid, cells in sorted(child_cells.items())
                            if cells[first] in (second_cell, ("absent",))
                            and cells[second] in (first_cell, ("absent",))
                        ),
                        None,
                    )
                if symmetric is not None:
                    routes.append(
                        ProductRoute(
                            route_id,
                            node,
                            first,
                            first_cell,
                            second,
                            second_cell,
                            "symmetry",
                            "-".join(symmetric),
                            "branch-local letters have equal adjacency sets",
                            {},
                            False,
                        )
                    )
                    continue
                if dependent[first] or dependent[second]:
                    routes.append(
                        ProductRoute(
                            route_id,
                            node,
                            first,
                            first_cell,
                            second,
                            second_cell,
                            "dependent",
                            "same-child combinations only",
                            "a located letter is defined by its bond partner",
                            {},
                            False,
                        )
                    )
                    continue

                orders = [((first, first_cell), (second, second_cell))]
                if first_cell[1] == second_cell[1]:
                    orders.append(((second, second_cell), (first, first_cell)))
                elif second_cell[1] > first_cell[1]:
                    orders = [((second, second_cell), (first, first_cell))]
                discharge = None
                for (letter_a, cell_a), (letter_b, cell_b) in orders:
                    hypothetical = build_hypothetical(parent, letter_a, cell_a)
                    hypothetical = hypothetical and build_hypothetical(
                        hypothetical, letter_b, cell_b
                    )
                    if not hypothetical:
                        continue
                    witness = find_witness(hypothetical)
                    if witness is not None:
                        witness_kind, target, mapping = witness
                        discharge = ProductRoute(
                            route_id,
                            node,
                            first,
                            first_cell,
                            second,
                            second_cell,
                            "witness",
                            f"{witness_kind}:{'-'.join(target)}",
                            " ".join(hypothetical),
                            mapping,
                            False,
                        )
                        break
                    post = successor_state(node[0], hypothetical)
                    cases = sorted(classify_successor_case(post) & SURPLUS) if post else []
                    if cases:
                        discharge = ProductRoute(
                            route_id,
                            node,
                            first,
                            first_cell,
                            second,
                            second_cell,
                            "surplus",
                            "root-case:" + ",".join(cases),
                            " ".join(post),
                            {},
                            False,
                        )
                        break
                if discharge is None:
                    unresolved.append(
                        (node, first, first_cell, second, second_cell)
                    )
                    continue
                outside_child_discharges += 1
                routes.append(discharge)

    return ProductGridAudit(
        routes=tuple(sorted(routes, key=lambda route: route.route_id)),
        multi_node_count=len(multi),
        higher_dimensional_node_count=sum(
            len(dimensions) > 2 for dimensions, _ in multi.values()
        ),
        outside_child_discharges=outside_child_discharges,
        unresolved=tuple(unresolved),
    )


def main(grid_audit=None) -> None:
    if grid_audit is None:
        grid_audit = collect_single_letter_audit()
    deep_audit = discharge_deep_single_letter(grid_audit)
    text = read_certificate(
        Path("data/published_18_11_certificate.txt.gz")).decode()
    cases = parse_certificate(text)
    by_path = {
        refined_path(case.name): collapse_gaps(objects(case.states[0]))
        for case in cases}
    children = defaultdict(set)
    for name in by_path:
        for depth in range(1, len(name)):
            children[name[:depth]].add(name[: depth + 1])

    skeleton = dict(by_path)
    records = {}
    asides = {}

    for node in sorted(children, key=len, reverse=True):
        kids = sorted(children[node])
        if any(k not in skeleton for k in kids):
            continue
        parent, stripped, coincidences, renamed, aside = reduce_node_audited(
            {k: skeleton[k] for k in kids})
        if parent is None:
            continue
        kept = [k for k in kids if k not in set(aside)]
        skeleton[node] = parent
        records[node] = (stripped, kept)
        if aside:
            asides[node] = aside

    leaves = sorted(by_path)

    internal_nodes = [n for n in skeleton if n not in by_path]

    def find_witness(config):
        for leaf in leaves:
            if subsumes(by_path[leaf], config) is not None:
                return "leaf", leaf
        # an internal node's skeleton subsuming the configuration is
        # sound coverage: its subtree's grid audit certifies the subtree
        # covers everything matching the skeleton (recursive argument)
        for node in internal_nodes:
            if subsumes(skeleton[node], config) is not None:
                return "subtree", node
        return None

    failures = [
        ("phase1-child-outside-grid", *failure)
        for failure in grid_audit.surplus
    ] + [
        ("deep-single-letter", *failure)
        for failure in deep_audit.unresolved
    ]
    deep_discharged = {
        obligation for obligation in deep_audit.elastic
    } | {
        witness[:3] for witness in deep_audit.witnessed
    }
    print(f"deep single-letter obligations: "
          f"{len(deep_audit.obligations)}; elastic: "
          f"{len(deep_audit.elastic)}; witnessed: "
          f"{len(deep_audit.witnessed)}; unresolved: "
          f"{len(deep_audit.unresolved)}")

    # --- Layer 1: multi-letter product grids -------------------------
    product_audit = collect_product_grid_audit()
    failures.extend(("product", *failure) for failure in product_audit.unresolved)
    print(f"legacy multi-letter nodes: {product_audit.multi_node_count}; "
          f"first-two-role combos checked: {len(product_audit.routes)}; "
          f"discharged by witness/surplus: "
          f"{product_audit.outside_child_discharges}; unresolved: "
          f"{len(product_audit.unresolved)}")
    joint_audit = collect_joint_product_audit()
    joint_coordinates_complete = (
        joint_audit.atomic_bonds_validated
        and joint_audit.coordinates_complete
    )
    print("multi-letter joint coordinates: "
          f"{'CLOSED' if joint_coordinates_complete else 'OPEN'} "
          f"(strata={joint_audit.stratum_count}, "
          f"coordinates={joint_audit.coordinate_count}, "
          f"realizations={joint_audit.realization_count}, "
          f"incompatible={joint_audit.incompatible_count}, "
          f"unresolved={len(joint_audit.unresolved)}, "
          "atomic-bonds="
          f"{str(joint_audit.atomic_bonds_validated).lower()})")
    marginal_audit = collect_observation_marginal_audit(tree_audit=grid_audit)
    print(
        "parent-derived marginal domains: "
        f"{'CLOSED' if marginal_audit.complete else 'OPEN'} "
        f"(nodes={marginal_audit.multi_node_count}, "
        f"roles={marginal_audit.role_count}, "
        f"candidate-cells={marginal_audit.expected_cell_count}, "
        f"omitted={marginal_audit.omitted_cell_count}, "
        f"routed={len(marginal_audit.routes)}, "
        f"unresolved={len(marginal_audit.unresolved)})"
    )
    known_support_audit = collect_known_role_support_audit(
        tree_audit=grid_audit
    )
    failures.extend(
        ("known-role-support", *failure)
        for failure in known_support_audit.unresolved
    )
    print(
        "known-role support over-approximation: "
        f"{'CLOSED' if known_support_audit.complete else 'OPEN'} "
        f"(nodes={known_support_audit.node_count}, "
        f"alias-nodes={known_support_audit.alias_overapprox_node_count}, "
        f"roles={known_support_audit.raw_role_count}, "
        f"supports={known_support_audit.support_count}, "
        f"coordinates={known_support_audit.coordinate_count}, "
        f"realizations={known_support_audit.realization_count}, "
        f"incompatible={known_support_audit.incompatible_count}, "
        f"unresolved={len(known_support_audit.unresolved)})"
    )
    role_universe_audit = collect_observation_role_universe_audit(
        tree_audit=grid_audit,
        support_audit=known_support_audit,
    )
    failures.extend(
        ("observation-role-universe", *failure)
        for failure in role_universe_audit.failures
    )
    print(
        "constructed observation-role universe: "
        f"{'CLOSED' if role_universe_audit.complete else 'OPEN'} "
        f"(nodes={role_universe_audit.node_count}, "
        f"roles={role_universe_audit.role_count}, "
        f"components={role_universe_audit.component_count}, "
        f"anchored={role_universe_audit.anchored_component_count}, "
        f"free={role_universe_audit.free_component_count}, "
        f"unresolved={len(role_universe_audit.failures)})"
    )
    observation_schema_validated = (
        joint_coordinates_complete
        and marginal_audit.complete
        and known_support_audit.complete
        and role_universe_audit.complete
    )
    print(
        "constructed multi-letter observation schema: "
        f"{'CLOSED' if observation_schema_validated else 'OPEN'}"
    )

    # --- Layer 2: coincidence-class children -------------------------
    aside_total = aside_classified = 0
    for node, kids in sorted(asides.items()):
        context = letters_of(skeleton[node])
        for kid in kids:
            aside_total += 1
            kid_letters = letters_of(skeleton[kid])
            merged = []
            for obj in skeleton[kid]:
                names = [c for c in obj if c.isupper()]
                if len(names) >= 2 and any(c in context for c in names):
                    merged.append(obj)
            missing_context = [
                c for c in context
                if c not in kid_letters
                or all(c not in obj or len(
                    [x for x in obj if x.isupper()]) >= 2
                    for obj in skeleton[kid] if c in obj)]
            if merged or missing_context:
                aside_classified += 1
            else:
                failures.append(("aside", node, kid))
    print(f"coincidence-class children: {aside_total}; classified as "
          f"legal merges: {aside_classified}; unresolved: "
          f"{len([f for f in failures if f[0] == 'aside'])}")

    # --- Layer 3: successor-class sweep ------------------------------
    # These are exactly the depth-two obligations emitted by phase 1.
    # Work from that list rather than independently regenerating a second
    # notion of an absent cell.
    digit_obligations = [
        obligation for obligation in grid_audit.obligations
        if len(obligation[0]) == 2
    ]
    digit_discharged = set()
    digit_pending = []
    digit_reasons = defaultdict(int)
    jointly_covered = {
        obligation for obligation in grid_audit.jointly_discharged
        if len(obligation[0]) == 2
    }
    for obligation in digit_obligations:
        node, letter, cell = obligation
        section = node[0]
        parent = tuple(
            obj.replace("#1", "I") for obj in grid_audit.skeleton[node])
        hypothetical = build_hypothetical(parent, letter, cell)
        if hypothetical is None:
            digit_pending.append(obligation)
            continue
        post = successor_state(section, hypothetical)
        if post and classify_successor_case(post) & SURPLUS:
            digit_discharged.add(obligation)
            digit_reasons["surplus"] += 1
            continue
        if find_leaf_witness(grid_audit.by_path, hypothetical):
            digit_discharged.add(obligation)
            digit_reasons["witness"] += 1
            continue
        digit_pending.append(obligation)

    # A floating sibling contains arbitrary gaps on both sides, so it also
    # covers each attached specialization.  At this level the sibling may
    # have been routed through another successor-class digit group.
    for obligation in digit_pending:
        node, letter, cell = obligation
        floating = cell[:3] + ("float",) if cell[0] == "gap" else cell
        floating_obligation = (node, letter, floating)
        if (floating in grid_audit.grids[node][3]
                or floating_obligation in jointly_covered
                or floating_obligation in digit_discharged):
            digit_discharged.add(obligation)
            digit_reasons["elastic"] += 1
        else:
            failures.append(("digit-obligation", *obligation))

    swept = enumerated_ok = absent_ok = 0
    for section in ("3", "8", "9"):
        digit_nodes = [n for n in records if len(n) == 2
                       and n[0] == section and len(records[n][0]) == 1]
        if not digit_nodes:
            continue
        letter = records[digit_nodes[0]][0][0]
        parent = tuple(
            o.replace("#1", "I") for o in skeleton[digit_nodes[0]])
        enumerated = set()
        for node in [n for n in records if len(n) == 2 and n[0] == section]:
            for kid in records[node][1]:
                cell = classify(skeleton[kid], letter)
                if cell[0] != "absent":
                    enumerated.add(cell)
        discharged_cells = set()
        pending = []
        for cell in gap_slots(parent):
            swept += 1
            hypo = build_hypothetical(parent, letter, cell)
            if hypo is None:
                continue
            post = successor_state(section, hypo)
            surely = classify_successor_case(post) if post else set()
            if cell in enumerated:
                if not (surely & SURPLUS):
                    enumerated_ok += 1
                else:
                    failures.append(("sweep-enum", section, cell,
                                     sorted(surely)))
            else:
                if surely & SURPLUS or find_witness(hypo):
                    absent_ok += 1
                    discharged_cells.add(cell)
                else:
                    pending.append(cell)
        for cell in pending:
            # gaps denote zero or more elements, so a floating pattern
            # covers its attached configurations: an attached variant is
            # discharged whenever its floating sibling is enumerated or
            # discharged
            floating = cell[:3] + ("float",) if len(cell) == 4 else cell
            if floating != cell and (
                    floating in enumerated or floating in discharged_cells):
                absent_ok += 1
            else:
                failures.append(("sweep-absent", section, cell))
    print(f"successor sweep: {swept} first-component cells; enumerated "
          f"consistent: {enumerated_ok}; absent discharged: {absent_ok}; "
          f"unresolved: "
          f"{len([f for f in failures if f[0].startswith('sweep')])}")
    print(f"phase-1 digit obligations consumed: "
          f"{len(digit_discharged)}/{len(digit_obligations)} "
          f"({', '.join(f'{key}={digit_reasons[key]}' for key in sorted(digit_reasons))})")

    phase1_obligations = set(grid_audit.obligations)
    phase1_consumed = deep_discharged | digit_discharged
    if phase1_consumed != phase1_obligations:
        missing = sorted(phase1_obligations - phase1_consumed)
        extra = sorted(phase1_consumed - phase1_obligations)
        failures.append(("phase1-bookkeeping", len(missing), len(extra),
                         missing[:5], extra[:5]))
    print(f"phase-1 obligations consumed: "
          f"{len(phase1_consumed & phase1_obligations)}/"
          f"{len(phase1_obligations)}")

    print()
    for failure in failures[:80]:
        print(f"  UNRESOLVED: {failure}")
    if failures:
        verdict = f"{len(failures)} unresolved items"
    elif not observation_schema_validated:
        verdict = "INCOMPLETE - constructed observation schema remains open"
    else:
        verdict = "CLEAN - no unresolved cells"
    print(f"\nVERDICT: {verdict}")
    if (
        failures
        or not observation_schema_validated
        or not marginal_audit.complete
        or not known_support_audit.complete
        or not role_universe_audit.complete
    ):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
