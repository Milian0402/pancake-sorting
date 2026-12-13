#!/usr/bin/env python3
"""Swing 8, first sitting: how regular is the unarchived dispatch tree?

The leaf names encode the search tree's branch paths (8-1b-h-p-l). This
script rebuilds the tree shape from the names and tests the observation
language read off the raw child listings: each internal node locates or
identifies a small set of elements, and its children enumerate the
admissible outcomes - the element at each gap position in each local
shape (singleton, left block end, right block end), fused into an
existing anonymous block end, or coinciding with an already-named letter
(in which case a gap collapses). Un-observing an outcome (folding the
located letters back into gaps, restoring collapsed gaps) must reduce
every child of a node to one identical parent skeleton, bottom-up to the
section roots.

The reduction is greedy but verified: letters are stripped only while
doing so strictly reduces the number of distinct child skeletons, and a
node counts as reduced only if the children end exactly equal (or equal
modulo collapsed gaps, the coincidence form). The fraction of nodes that
reduce, and the census of skipped child-name cells (the applet's pruned
impossible outcomes), measure whether full reconstruction with a
coverage audit is a few sessions or genuinely hard. Nothing here claims
coverage.
"""

from __future__ import annotations

import re
import sys
from collections import Counter, defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from verify_published_certificate import parse_certificate, read_certificate

LETTER = re.compile(r"[A-Z]")
TOKEN = re.compile(r"[A-Z]|#\d+")
MIXED_SEGMENT = re.compile(r"(\d+)([a-z]+)")


def refined_path(name: str) -> tuple[str, ...]:
    """Split each mixed digit+letter segment (1b) into two tree levels.
    The digit level groups a section's leaves by the paper's case class
    of the located element's context (3-1* and 3-3* share one identical
    pre-observation skeleton, so the digit is a classification of what
    the observation will find, not of the current state); the letter
    level enumerates the position-and-shape outcomes within the class."""
    parts = name.split("-")
    out = [parts[0]]
    for segment in parts[1:]:
        match = MIXED_SEGMENT.fullmatch(segment)
        if match:
            out.extend(match.groups())
        else:
            out.append(segment)
    return tuple(out)


def objects(state: str) -> list[str]:
    return [o for o in state.replace("|", " ").split() if o]


def letters_of(objs) -> set[str]:
    return set(TOKEN.findall("".join(objs)))


def collapse_gaps(objs) -> tuple[str, ...]:
    out: list[str] = []
    for obj in objs:
        if obj == "_" and out and out[-1] == "_":
            continue
        out.append(obj)
    return tuple(out)


def gapfree(objs: tuple[str, ...]) -> tuple[str, ...]:
    return tuple(o for o in objs if o != "_")


def fragment_variants(fragment: str, side: str) -> set[str]:
    """A fragment left over after removing a letter keeps or drops the bond
    that faced the letter: stripping J from S~J leaves the block S~ (the
    bond predates the observation), while stripping G from ~G*H leaves the
    singleton H (the observation created the bond). Both readings are
    generated; unification picks the one the siblings confirm."""
    trimmed = fragment.rstrip("~*") if side == "left" else fragment.lstrip("~*")
    return {fragment, trimmed}


def strip_variants(objs: tuple[str, ...], letter: str) -> set[tuple[str, ...]]:
    """All readings of un-observing `letter` (its object folds back into a
    gap; shared objects split into fragments with both bond readings)."""
    results: set[tuple[str, ...]] = set()
    position = next(
        (i for i, obj in enumerate(objs) if letter in obj), None)
    if position is None:
        return {objs}
    obj = objs[position]
    left, right = obj.split(letter, 1)
    for lv in fragment_variants(left, "left"):
        for rv in fragment_variants(right, "right"):
            pieces = []
            for value in (lv, rv):
                if LETTER.search(value):
                    pieces.append(value)
                elif not pieces or pieces[-1] != "_":
                    pieces.append("_")
            if not pieces:
                pieces = ["_"]
            candidate = list(objs[:position]) + pieces + list(objs[position + 1:])
            results.add(collapse_gaps(candidate))
    return results


def reduce_node(kid_skeletons: dict) -> tuple:
    """Return (parent_skeleton, stripped_letters, coincidences) or
    (None, reason, None). A child agrees with the reference when some
    reading of its reductions matches the reference exactly, or matches it
    with gaps removed and no greater length (a coincidence outcome that
    collapsed a gap)."""
    current: dict = {k: {s} for k, s in kid_skeletons.items()}
    stripped: list[str] = []

    def disagreement() -> int:
        votes: Counter[tuple[str, ...]] = Counter()
        for variants in current.values():
            for shape in {gapfree(v) for v in variants}:
                votes[shape] += 1
        if not votes:
            return len(current)
        top = max(votes, key=lambda s: (votes[s], s))
        return sum(
            1 for variants in current.values()
            if top not in {gapfree(v) for v in variants})

    for _ in range(8):
        if disagreement() == 0:
            break
        every = set().union(
            *(letters_of(v) for vs in current.values() for v in vs))
        best_letter, best_score = None, disagreement()
        for letter in sorted(every):
            trial = {
                k: {r for v in vs for r in strip_variants(v, letter)}
                for k, vs in current.items()}
            saved = current
            current = trial
            score = disagreement()
            current = saved
            if score < best_score:
                best_letter, best_score = letter, score
        if best_letter is None:
            break
        stripped.append(best_letter)
        current = {
            k: {r for v in vs for r in strip_variants(v, best_letter)}
            for k, vs in current.items()}

    votes: Counter[tuple[str, ...]] = Counter()
    for variants in current.values():
        for shape in {gapfree(v) for v in variants}:
            votes[shape] += 1
    top = max(votes, key=lambda s: (votes[s], s)) if votes else None
    if top is None:
        return None, "no common shape", None
    candidates = [
        v for vs in current.values() for v in vs if gapfree(v) == top]
    reference = max(candidates, key=lambda v: (len(v), v), default=None)
    if reference is None:
        return None, "no common shape", None
    coincidences = []
    for kid, variants in current.items():
        matching = [v for v in variants if gapfree(v) == top
                    and len(v) <= len(reference)]
        if not matching:
            example = min(variants, key=len)
            return None, (f"irreducible after stripping {stripped}: "
                          f"{' '.join(example)} vs {' '.join(reference)}"), None
        if reference not in matching:
            coincidences.append(kid)
    return reference, stripped, coincidences


def canonical_variants(skel: tuple[str, ...], context: set[str]):
    """Rename letters outside `context` to positional placeholders (#1,
    #2, ... in order of appearance) so sibling subtrees that selected
    different fresh names unify; additionally, a fresh letter naming a
    block end may anonymize entirely (siblings sometimes leave the same
    end anonymous). Cyclic-order preservation of the renaming is checked
    later by the verified forward pass, not here."""
    fresh = [
        letter for letter in dict.fromkeys(LETTER.findall("".join(skel)))
        if letter not in context]
    mapping = {letter: f"#{index}" for index, letter in enumerate(fresh, 1)}
    renamed = tuple(
        "".join(mapping.get(ch, ch) for ch in obj) for obj in skel)
    variants = {renamed}
    for letter in fresh:
        placeholder = mapping[letter]
        dropped = []
        for obj in renamed:
            if placeholder in obj:
                remainder = obj.replace(placeholder, "")
                if TOKEN.search(remainder):
                    dropped.append(remainder)
                else:
                    dropped.append("_" if "~" in obj else obj)
            else:
                dropped.append(obj)
        variants.add(collapse_gaps(dropped))
    return variants


def coincidence_fused(skel: tuple[str, ...], context: set[str]) -> set[str]:
    """Context letters that appear only fused inside a larger object
    (their separate context position gone): the coincidence-outcome
    fingerprint."""
    fused = set()
    for letter in context:
        holders = [obj for obj in skel if letter in obj]
        if holders and all(
                len(LETTER.findall(obj)) > 1 for obj in holders):
            fused.add(letter)
    return fused


def reduce_node_renaming(kid_skeletons: dict) -> tuple:
    """reduce_node with the renaming layer: on failure, retry with fresh
    letters canonicalized to placeholders, setting aside children whose
    context letters moved into fused objects (coincidence classes).
    Returns (parent, stripped, coincidences, renamed, aside) or a
    failure tuple with parent None."""
    parent, info, coincidences = reduce_node(kid_skeletons)
    if parent is not None:
        return parent, info, coincidences, [], []
    letter_sets = [letters_of(s) for s in kid_skeletons.values()]
    context = set.intersection(*letter_sets)
    baseline_fused = coincidence_fused(
        max(kid_skeletons.values(), key=lambda s: len(letters_of(s))),
        context)
    aside = []
    kept = {}
    for kid, skel in kid_skeletons.items():
        if coincidence_fused(skel, context) - baseline_fused:
            aside.append(kid)
        else:
            kept[kid] = skel
    if not kept:
        return None, "all children are coincidence classes", None, [], aside
    canonical = {
        kid: canonical_variants(skel, context) for kid, skel in kept.items()}
    seeds = {kid: min(variants) for kid, variants in canonical.items()}
    parent, info, coincidences = reduce_node(seeds)
    if parent is None:
        for kid, variants in canonical.items():
            for variant in sorted(variants):
                trial = dict(seeds)
                trial[kid] = variant
                parent, info, coincidences = reduce_node(trial)
                if parent is not None:
                    seeds = trial
                    break
            if parent is not None:
                break
    if parent is None:
        return None, info, None, [], aside
    renamed = [kid for kid in kept if seeds[kid] != kid_skeletons[kid]]
    return parent, info, coincidences, renamed, aside


def classify_cell(child: tuple[str, ...], letter: str) -> tuple:
    """Map a child skeleton to the observation cell containing ``letter``."""
    position = next(
        (index for index, obj in enumerate(child) if letter in obj), None
    )
    if position is None:
        return ("absent",)
    obj = child[position]
    left, right = obj.split(letter, 1)
    before = sum(1 for item in child[:position] if item != "_")
    if LETTER.search(left) or LETTER.search(right):
        return (
            "fuse",
            before,
            "right" if LETTER.search(left) else "left",
        )
    top_attached = position > 0 and child[position - 1] != "_"
    bottom_attached = position + 1 < len(child) and child[position + 1] != "_"
    attachment = {
        (False, False): "float",
        (True, False): "top",
        (False, True): "bot",
        (True, True): "both",
    }[(top_attached, bottom_attached)]
    if not left and not right:
        return ("gap", before, "singleton", attachment)
    if not left and right.startswith("~"):
        return ("gap", before, "left-end", attachment)
    if left.endswith("~") and not right:
        return ("gap", before, "right-end", attachment)
    return ("odd", obj)


def build_hypothetical(
    parent: tuple[str, ...], letter: str, cell: tuple
) -> tuple[str, ...] | None:
    """Insert ``letter`` into a parent skeleton at one observation cell."""
    kind = cell[0]
    if kind == "gap":
        anchor, shape = cell[1], cell[2]
        attachment = cell[3] if len(cell) > 3 else "float"
        obj = {
            "singleton": letter,
            "left-end": f"{letter}~",
            "right-end": f"~{letter}",
        }[shape]
        pieces = {
            "float": ["_", obj, "_"],
            "top": [obj, "_"],
            "bot": ["_", obj],
            "both": [obj],
        }[attachment]
        out: list[str] = []
        seen = 0
        placed = False
        for item in parent:
            if item == "_" and seen == anchor and not placed:
                out.extend(pieces)
                placed = True
                continue
            if item != "_":
                seen += 1
            out.append(item)
        return collapse_gaps(out) if placed else None
    if kind == "fuse":
        _, anchor, side = cell
        out = []
        seen = 0
        placed = False
        for item in parent:
            if item != "_":
                if seen == anchor:
                    if side == "left" and item.startswith("~"):
                        out.append(letter + item)
                        placed = True
                        seen += 1
                        continue
                    if side == "left" and TOKEN.fullmatch(item):
                        out.append(f"{letter}~{item}")
                        placed = True
                        seen += 1
                        continue
                    if side == "right" and item.endswith("~"):
                        out.append(item + letter)
                        placed = True
                        seen += 1
                        continue
                    if side == "right" and TOKEN.fullmatch(item):
                        out.append(f"{item}~{letter}")
                        placed = True
                        seen += 1
                        continue
                seen += 1
            out.append(item)
        return tuple(out) if placed else None
    return None


def parent_frame(
    child: tuple[str, ...], letter: str, parent: tuple[str, ...]
) -> tuple[str, ...]:
    """Remove other newly located letters before classifying ``letter``."""
    reduced = child
    others = letters_of(child) - letters_of(parent) - {letter}
    for other in sorted(others):
        out = []
        for obj in reduced:
            if other in obj:
                remainder = obj.replace(other, "")
                out.append(remainder if LETTER.search(remainder) else "_")
            else:
                out.append(obj)
        reduced = collapse_gaps(out)
    return reduced


def restore_fixed_context(
    kid_skeletons: dict,
    parent: tuple[str, ...],
    stripped: list[str],
    kept: list,
) -> tuple[tuple[str, ...], list[str]]:
    """Restore letters stripped by reduction although their cell is fixed.

    Such a letter is context shared by every kept child, not an observation
    made at this dispatch node.  Keeping it stripped changes the controller's
    semantic state even though the raw child reduction still unifies.
    """
    if not stripped or not kept:
        return parent, stripped
    changed = True
    while changed:
        changed = False
        candidates = set().union(
            *(letters_of(kid_skeletons[kid]) for kid in kept)
        ) - letters_of(parent)
        for letter in sorted(candidates):
            cells = {
                classify_cell(
                    parent_frame(kid_skeletons[kid], letter, parent),
                    letter,
                )
                for kid in kept
            }
            if len(cells) != 1:
                continue
            cell = cells.pop()
            if cell[0] == "absent":
                continue
            restored = build_hypothetical(parent, letter, cell)
            if restored is not None:
                parent = restored
                stripped = [value for value in stripped if value != letter]
                changed = True
    return parent, stripped


def reduce_node_audited(kid_skeletons: dict) -> tuple:
    """Canonical reduction used by the compiler and end-to-end audits."""
    parent, stripped, coincidences, renamed, aside = reduce_node_renaming(
        kid_skeletons
    )
    if parent is None:
        return parent, stripped, coincidences, renamed, aside
    kept = [kid for kid in kid_skeletons if kid not in set(aside)]
    parent, stripped = restore_fixed_context(
        kid_skeletons, tuple(parent), list(stripped), kept
    )
    return parent, stripped, coincidences, renamed, aside


SEGMENT_ORDER = [chr(c) for c in range(ord("a"), ord("z") + 1)]
SEGMENT_ORDER += ["a" + chr(c) for c in range(ord("a"), ord("z") + 1)]
SEGMENT_RANK = {seg: i for i, seg in enumerate(SEGMENT_ORDER)}


def skipped_cells(segments: list[str]) -> int:
    ranks = sorted(SEGMENT_RANK[s] for s in segments if s in SEGMENT_RANK)
    if not ranks:
        return 0
    return (ranks[-1] - ranks[0] + 1) - len(ranks)


def main() -> None:
    text = read_certificate(
        Path("data/published_18_11_certificate.txt.gz")).decode()
    cases = parse_certificate(text)

    by_path: dict[tuple[str, ...], tuple[str, ...]] = {}
    for case in cases:
        by_path[refined_path(case.name)] = collapse_gaps(
            objects(case.states[0]))

    children: dict[tuple[str, ...], set[tuple[str, ...]]] = defaultdict(set)
    for name in by_path:
        for depth in range(1, len(name)):
            children[name[:depth]].add(name[: depth + 1])
    internal = sorted(children, key=len, reverse=True)
    depth_hist = Counter(len(n) for n in by_path)
    print(f"leaves: {len(by_path)}; internal nodes: {len(internal)}; "
          f"leaf depths: {dict(sorted(depth_hist.items()))}")

    skeleton: dict[tuple[str, ...], tuple[str, ...]] = dict(by_path)
    reduced = 0
    strip_census: Counter[int] = Counter()
    coincidence_children = 0
    skipped_census: Counter[int] = Counter()
    failures = []
    for node in internal:
        kids = sorted(children[node])
        if any(k not in skeleton for k in kids):
            failures.append((node, "unreduced child subtree"))
            continue
        parent, info, coincidences = reduce_node(
            {k: skeleton[k] for k in kids})
        if parent is None:
            failures.append((node, info))
            continue
        skeleton[node] = parent
        reduced += 1
        strip_census[len(info)] += 1
        coincidence_children += len(coincidences)
        skipped_census[skipped_cells([k[-1] for k in kids])] += 1

    print(f"\nnodes reduced cleanly: {reduced} of {len(internal)} "
          f"({100.0 * reduced / len(internal):.1f}%)")
    print(f"letters observed per node: {dict(sorted(strip_census.items()))}")
    print(f"coincidence (gap-collapsing) children: {coincidence_children}")
    print(f"skipped outcome cells per node (pruned impossible outcomes): "
          f"{dict(sorted(skipped_census.items()))}")

    print("\nsection-root skeletons (pre-observation state of each family):")
    for root in sorted({n[:1] for n in by_path if len(n) > 1}):
        if root in skeleton:
            print(f"  section {root[0]}: {' '.join(skeleton[root])}")
        else:
            print(f"  section {root[0]}: UNREDUCED")

    print(f"\nfailures: {len(failures)}")
    for node, reason in failures[:12]:
        print(f"  {'-'.join(node)}: {reason}")


if __name__ == "__main__":
    main()
