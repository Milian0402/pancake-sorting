"""Extract the old case list and its exact words from the bundled 21/13 experiments."""

import argparse
import csv
import json
import sys
from pathlib import Path


def extract(repo):
    base = repo.resolve() / "experiments" / "base"
    table = base.parent / "search85" / "original-3218.csv"
    sys.path.insert(0, str(base))
    from replay21 import records
    from verify21 import key

    with table.open() as f:
        rows = list(csv.DictReader(f))
    buckets = {row["key"]: [] for row in rows}
    for state, word in records():
        k = key(state)
        if k in buckets:
            buckets[k].append(word)
    assert all(buckets.values()) and len(buckets) == len(rows) == 3218
    for i, row in enumerate(rows):
        assert int(row["index"]) == i
        yield [
            i,
            row["original_8_11_5"],
            row["tree_obstruction"],
            row["alternative_16_21_10"],
            json.loads(row["key"]),
            buckets[row["key"]],
        ]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    data = "".join(json.dumps(r, separators=(",", ":")) + "\n" for r in extract(args.checkout))
    path = Path(__file__).with_name("history.jsonl")
    if args.write:
        path.write_text(data)
    if path.read_text() != data:
        raise SystemExit("The historical lookup differs from this checkout.")
    print("All 3,218 keys and their original words match the checkout.")
