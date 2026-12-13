"""Time the same Python conversion for all three contestants, then the actual public API."""

import csv
import ctypes
import functools
import random
import sys
import time
from array import array
from pathlib import Path
from statistics import median

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from solver import pancakes as engine

cint = ctypes.c_int
buf = ctypes.POINTER(cint)
lib = None
native = engine._load()


@functools.lru_cache(maxsize=256)
def layout(n):
    # Match the public packer and buffer-type cache for all three adapters.
    pack, convert, _, _, _ = engine._layout(native, n, True)
    return pack, convert, cint * (2 * n + 32)


def adapter(p, method):
    p = engine._checked_input(p)
    n = len(p)
    pack, convert, allocate = layout(n)
    inp = convert(pack(*p) if pack else array("i", p))
    out = allocate()
    k = lib.measure_sort(method, inp, n, out, len(out))
    if k < 0:
        raise RuntimeError(f"Native miss or invalid output {method} {n} {k}")
    return out[:k]


def independent(p, w):
    n = len(p)
    inp = (cint * n).from_buffer(array("i", p))
    cuts = (cint * len(w)).from_buffer(array("i", w))
    return native.pancake_scale_check(inp, n, cuts, len(w)) == 1


def methods_for_run(extension):
    global lib
    if extension:
        if engine.quick is engine._portable_quick:
            raise RuntimeError("The CPython shortcut is not installed")
        sys.path.insert(0, str(Path(".build").resolve()))
        import _pancake_reference as ref

        methods = [lambda x: ref.gates(x), lambda x: ref.chitturi(x), lambda x: ref.quick(x)]
    else:
        # Keep this measurement portable even if the optional bridge exists.
        engine.quick = engine._portable_quick
        lib = ctypes.CDLL(str(Path(".build/measure.so").resolve()))
        lib.measure_sort.argtypes = [cint, buf, cint, buf, cint]
        lib.measure_sort.restype = cint
        methods = [lambda x: adapter(x, 0), lambda x: adapter(x, 2), lambda x: adapter(x, 3)]
    methods.extend([lambda x: engine.sort(x, "quick"), lambda x: engine.quick(x)])
    return methods


def run(folder, extension=False):
    folder.mkdir(exist_ok=True, parents=True)
    names = ("gates", "chitturi", "quick", "public_quick", "direct_quick")
    methods = methods_for_run(extension)
    with (
        (folder / "python_times.csv").open("w") as data,
        (folder / "python_summary.csv").open("w") as summary,
    ):
        raw = csv.writer(data, lineterminator="\n")
        averages = csv.writer(summary, lineterminator="\n")
        raw.writerow(["n", "batch", "samples", "round", "position", "method", "elapsed_ns"])
        averages.writerow(
            [
                "n",
                "stacks",
                *[n + "_ns" for n in names],
                "gp_over_public",
                "c09_over_public",
                "gp_over_adapter",
                "c09_over_adapter",
                "gp_over_direct",
                "c09_over_direct",
            ]
        )
        for n in [2, 4, 8, 12, 24, 100, 256, 512, 1000, 2304, 4096, 8192, 16384, 100000]:
            number = max(1, min(256, 4096 // n))
            repeats = 11 if n < 100000 else 7
            times = [[] for _ in names]
            for batch in range(repeats):
                rng = random.Random((0x26EE51 << 32) + 32 * n + batch)
                stacks = [rng.sample(range(n), n) for _ in range(number)]
                golden = [[fn(x) for x in stacks] for fn in methods]
                if not golden[2] == golden[3] == golden[4] or any(
                    not independent(x, w) for words in golden[:3] for x, w in zip(stacks, words)
                ):
                    raise RuntimeError(f"Preflight mismatch n={n} batch={batch}")
                order = list(range(len(names)))
                rng.shuffle(order)
                samples = [[] for _ in names]
                for r in range(len(order)):
                    for pos, who in enumerate(order[r:] + order[:r]):
                        fn = methods[who]
                        start = time.perf_counter_ns()
                        results = [fn(x) for x in stacks]
                        elapsed = time.perf_counter_ns() - start
                        if results != golden[who]:
                            raise RuntimeError(
                                f"Output changed in {names[who]} n={n} batch={batch}"
                            )
                        del results
                        raw.writerow([n, batch, number, r, pos, names[who], elapsed])
                        samples[who].append(elapsed / number)
                for i, t in enumerate(times):
                    t.append(median(samples[i]))
            speedups = [
                median(x / y for x, y in zip(t, times[target]))
                for target in (3, 2, 4)
                for t in times[:2]
            ]
            averages.writerow([n, repeats * number, *map(median, times), *speedups])
            data.flush()
            summary.flush()


if __name__ == "__main__":
    if sys.argv[1] == "build":
        from solver.build_extension import build

        build(
            "_pancake_reference",
            Path(".build"),
            ["python_reference.cpp", "native.cpp", "historical.cpp"],
            [Path(".build")],
        )
    else:
        run(Path(sys.argv[1]), sys.argv[2:] == ["--extension"])
