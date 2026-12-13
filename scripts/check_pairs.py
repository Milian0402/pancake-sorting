"""Compare the November matching search with every cell in data/pairs.csv."""

import csv
from pathlib import Path
import re
import subprocess
import sys


def main():
    binary = Path(sys.argv[1]).resolve(strict=True)
    data = Path(__file__).resolve().parents[1] / "data/pairs.csv"
    with data.open(newline="") as stream:
        for n, row in zip(range(6, 17, 2), csv.DictReader(stream), strict=True):
            raw = subprocess.check_output([binary, str(n), "1", "0"], text=True)
            sizes = re.search(r"n=(\d+) states=(\d+) max=(\d+)", raw)
            expected = (str(n), row["matchings"], row["maximum"])
            if not sizes or sizes.groups() != expected or row["n"] != str(n):
                raise ValueError(f"Different size or maximum at n={n}")
            levels = re.findall(r"^\s*d=(\d+): (\d+)$", raw, re.MULTILINE)
            counts = {int(k): int(count) for k, count in levels}
            if list(counts) != list(range(int(row["maximum"]) + 1)):
                raise ValueError(f"Unexpected distance layers at n={n}")
            if any(counts.get(k, 0) != int(row[f"d{k}"]) for k in range(11)):
                raise ValueError(f"Distance histogram differs at n={n}")
            print(
                f"{n} labels  {sum(counts.values()):,} matchings  maximum {max(counts)}"
            )


if __name__ == "__main__":
    main()
