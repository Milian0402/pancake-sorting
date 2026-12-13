#!/usr/bin/env python3
"""Translate the published 18/11 leaf cases into reveal-game seed states.

Grammar (verified in data/champion_analysis.md): initial state line of each
leaf, objects whitespace-separated with ``|`` also a separator; ``_`` is an
anonymous gap; a lone letter is a singleton; anything with ``~`` is a block,
with letters naming labeled endpoints and missing sides anonymous.
Alphabet-consecutive letters that both occur are the certificate's declared
target adjacencies; when the pair is the two ends of one block it is that
block's interior, which our token already carries, not an edge.

Output: a seed TSV in the certificate state format consumed by
``lazy_reveal_game --seed`` / ``reveal_core lazy`` (columns state, tokens,
edges, marker; remaining columns padded), one row per distinct canonical
case. The one ``*``-marked induction case (9-1c-p) is skipped.
"""

from __future__ import annotations

import argparse
import gzip
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from cyclic_cases import Case, canonical, case_key, format_edges, format_tokens


def parse_state_objects(line: str) -> list[str]:
    return [item for item in line.replace("|", " ").split() if item]


def translate_state(objects: list[str]):
    """Return a canonical Case for one state line, or None if untranslatable."""
    tokens: list = []
    letter_ids: dict[str, int] = {}
    next_id = 0

    def id_for(letter: str | None) -> int:
        nonlocal next_id
        if letter is None:
            value = next_id
            next_id += 1
            return value
        if letter not in letter_ids:
            letter_ids[letter] = next_id
            next_id += 1
        return letter_ids[letter]

    block_end_pairs: set[tuple[str, str]] = set()
    for obj in objects:
        if obj == "_":
            tokens.append(None)
            continue
        if "*" in obj:
            return None
        if "~" not in obj:
            if not re.fullmatch(r"[A-Z]", obj):
                return None
            ident = id_for(obj)
            tokens.append((ident, ident))
            continue
        match = re.fullmatch(r"([A-Z]?)~([A-Z]?)", obj)
        if not match:
            return None
        left, right = match.group(1) or None, match.group(2) or None
        left_id = id_for(left)
        right_id = id_for(right)
        if left_id == right_id:
            return None
        tokens.append((left_id, right_id))
        if left and right:
            block_end_pairs.add(tuple(sorted((left, right))))

    edges = set()
    for letter, ident in letter_ids.items():
        successor = chr(ord(letter) + 1)
        if successor in letter_ids:
            pair = tuple(sorted((letter, successor)))
            if pair in block_end_pairs:
                continue  # a length-2 block's interior, carried by the token
            a, b = ident, letter_ids[successor]
            edges.add((min(a, b), max(a, b)))

    try:
        return canonical(Case(tuple(tokens), frozenset(edges), False))
    except ValueError:
        return None


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("certificate", help="published_18_11_certificate.txt.gz")
    parser.add_argument("output", help="seed TSV path")
    args = parser.parse_args()

    text = gzip.open(args.certificate, "rt").read().splitlines()
    seeds: dict[tuple, Case] = {}
    cases = 0
    skipped = 0
    token_histogram: dict[int, int] = {}

    header = re.compile(r"^\([0-9][-0-9a-z]*\)$")
    index = 0
    while index < len(text):
        if header.match(text[index].strip()):
            state_line = text[index + 1].strip()
            cases += 1
            translated = translate_state(parse_state_objects(state_line))
            if translated is None:
                skipped += 1
            else:
                count = sum(1 for token in translated.tokens if token is not None)
                token_histogram[count] = token_histogram.get(count, 0) + 1
                seeds.setdefault(case_key(translated), translated)
            index += 2
        else:
            index += 1

    with Path(args.output).open("w") as handle:
        handle.write("state\ttokens\tedges\tmarker\tcredit\taction\t"
                     "outcome_index\ttarget\tdrop\tcost\ttag\n")
        for number, case in enumerate(seeds.values()):
            handle.write(
                f"seed{number}\t{format_tokens(case.tokens)}\t"
                f"{format_edges(case.edges)}\t\t0\tterminal\t0\t-\t0\t0\t-\n"
            )

    print(
        f"cases seen {cases}, skipped {skipped}, distinct canonical seeds "
        f"{len(seeds)}, token histogram {dict(sorted(token_histogram.items()))}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
