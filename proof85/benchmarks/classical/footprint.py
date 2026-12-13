"""Measure each method in a fresh process, including any needed book load."""

import csv
import random
import statistics
import subprocess
import sys
from pathlib import Path


def run(folder):
    folder.mkdir(exist_ok=True, parents=True)
    order = random.Random(728194)
    with (folder / "processes.csv").open("w") as data, (folder / "memory.csv").open("w") as summary:
        raw = csv.writer(data, lineterminator="\n")
        out = csv.writer(summary, lineterminator="\n")
        raw.writerow(
            ["n", "sample", "method", "initial_bytes", "peak_bytes", "first_ns", "flips", "source"]
        )
        out.writerow(
            ["n", "method", "processes", "median_peak_bytes", "max_peak_bytes", "median_first_ns"]
        )
        for n in [4096, 100000, 1000000, 2000000]:
            # Test modes that always use the proof book only above the beam limit.
            ids = [0, 2, 3] + ([4, 5, 7, 8] if n == 100000 else [])
            samples = 3 if n >= 1000000 else 5
            values = {}
            for rep in range(samples):
                order.shuffle(ids)
                words = {}
                for method in ids:
                    cmd = [".build/footprint", "../../lean", str(n), str(method), str(rep)]
                    line = subprocess.check_output(cmd, text=True).strip().split(",")
                    if len(line) != 8 or list(map(int, line[:2])) != [n, rep]:
                        raise ValueError(f"Bad measurement {line}")
                    if int(line[4]) < int(line[3]) or int(line[5]) <= 0:
                        raise ValueError(f"Invalid high-water mark or time {line}")
                    values.setdefault(line[2], []).append((int(line[4]), int(line[5])))
                    words[method] = int(line[6])
                    raw.writerow(line)
                for k in (4, 5):
                    if k in words and words[k] != words[k + 3]:
                        raise ValueError("Changed length in a search policy")
                data.flush()
            for name in sorted(values):
                peaks, durations = zip(*values[name])
                if len(peaks) != samples:
                    raise ValueError(name)
                out.writerow(
                    [
                        n,
                        name,
                        samples,
                        statistics.median(peaks),
                        max(peaks),
                        statistics.median(durations),
                    ]
                )
            print("Finished independent processes", n, flush=True)
            summary.flush()


if __name__ == "__main__":
    run(Path(sys.argv[1]))
