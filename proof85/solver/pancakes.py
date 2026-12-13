"""Sort unsigned pancake stacks. The first entry is the top.

Build the native accelerator with sh build.sh. Build the Lean executable for
mode="lean", certify=True, or use without the native library.
"""

from __future__ import annotations

import argparse
import ctypes
import functools
import json
import os
import subprocess
from array import array
from collections.abc import Iterable
from contextlib import contextmanager
from pathlib import Path
from struct import Struct

ROOT = Path(__file__).resolve().parent
MODES = ("sprint", "balanced", "short")
ALL_MODES = ("quick", "array", *MODES, "lean", "scale", "book")
_NO_ALTERNATIVES = ()
SOURCES = (
    "sorted",
    "exact-prefix",
    "exact-stride",
    "intervals",
    "forward",
    "prior-forward",
    "inverse",
    "cyclic",
    "prior-inverse",
    "wide",
    "prior-wide",
    "quick-peel",
    "quick-array",
    "quick-runs",
    "quick-index",
    "quick-retry",
    "quick-repair",
    "quick-split",
    "quick-near",
)
EXPOSURE = 360
BEAM_LIMIT = 4_096
NATIVE_LIMIT = 2_000_000
CInt = ctypes.c_int
Buffer = ctypes.POINTER(CInt)


def cap(n: int) -> int:
    if type(n) is not int or n < 0:
        raise ValueError("A stack size must be a nonnegative integer")
    if n <= 2:
        return max(0, n - 1)
    if n <= 5:
        return n
    if n == 11:
        return 13
    rounds = max(0, n - 2 * EXPOSURE - 4) // (6 * (EXPOSURE + 1))
    return min((8 * n - 4 - rounds) // 5, max(n + 1, 2 * n - 10))


@functools.lru_cache(maxsize=1)
def _load():
    path = ROOT / ".build" / "pancakes.so"
    if not path.is_file():
        return None
    lib = ctypes.CDLL(str(path))
    lib.pancake_solve.argtypes = [Buffer, CInt, CInt, Buffer, CInt, Buffer]
    for name in ("pancake_quick", "pancake_array"):
        f = getattr(lib, name, None)
        if f is not None:
            f.argtypes = [Buffer, CInt, Buffer, CInt, Buffer]
            f.restype = CInt
    lib.pancake_check.argtypes = [Buffer, CInt, Buffer, CInt]
    lib.pancake_cap.argtypes = [CInt]
    for f in (lib.pancake_check, lib.pancake_cap, lib.pancake_solve):
        f.restype = CInt
    lib.pancake_open.argtypes = [ctypes.c_char_p]
    lib.pancake_open.restype = ctypes.c_void_p
    lib.pancake_close.argtypes = [ctypes.c_void_p]
    lib.pancake_close.restype = None
    lib.pancake_scale_cap.argtypes = [CInt]
    lib.pancake_scale.argtypes = [ctypes.c_void_p, Buffer, CInt, CInt, Buffer, CInt, Buffer]
    lib.pancake_scale_check.argtypes = [Buffer, CInt, Buffer, CInt]
    for f in (lib.pancake_scale_cap, lib.pancake_scale, lib.pancake_scale_check):
        f.restype = CInt
    return lib


def _direct_entry():
    """Only use an extension built for this interpreter after the native library."""
    from importlib import machinery, util

    if not machinery.EXTENSION_SUFFIXES:
        return None
    folder = ROOT / ".build"
    name = "_pancake_quick"
    file = folder / (name + machinery.EXTENSION_SUFFIXES[0])
    try:
        if file.stat().st_mtime_ns < (folder / "pancakes.so").stat().st_mtime_ns:
            return None
        spec = util.spec_from_file_location(name, file)
        if spec is None or spec.loader is None:
            return None
        module = util.module_from_spec(spec)
        spec.loader.exec_module(module)
        return module if hasattr(module, "bind") else None
    except (ImportError, OSError):
        return None


_direct = _direct_entry()


def data_path() -> Path:
    return Path(os.environ.get("PANCAKE_DATA", ROOT.parent / "lean")).resolve()


class _Book:
    def __init__(self, lib, directory):
        self.close = lib.pancake_close
        self.handle = lib.pancake_open(os.fsencode(directory))
        if not self.handle:
            raise OSError(f"Cannot load the proof files from {directory}")

    def __del__(self):
        if getattr(self, "handle", None):
            self.close(self.handle)


@functools.lru_cache(maxsize=1)
def _load_book(lib, directory):
    return _Book(lib, directory)


@functools.lru_cache(maxsize=256)
def _layout(lib, n, scale):
    # The two implementations of the bound are pure for a loaded library.
    # Cache only the types and packer. All mutable storage is per call.
    bound = cap(n)
    native_cap = lib.pancake_scale_cap if scale else lib.pancake_cap
    if native_cap(n) != bound:
        raise RuntimeError("The accelerator and Python bounds differ. Rebuild the library.")
    inp, out = CInt * n, CInt * bound
    call = getattr(lib, "pancake_quick", None) if scale else lib.pancake_solve
    if n <= 1024:
        return Struct(f"{n}i").pack, inp.from_buffer_copy, out, bound, call
    return None, inp.from_buffer, out, bound, call


def _scaled(p, mode, lib, stats):
    # Keep the book alive for the entire call, even if a concurrent user
    # changes the directory in the environment.
    book = _load_book(lib, data_path())
    n = len(p)
    pack, convert, allocate, bound, _ = _layout(lib, n, True)
    inp = convert(pack(*p) if pack else array("i", p))
    out = allocate()
    detail = (CInt * 6)()
    samples = {"scale": 0, "sprint": 0, "balanced": 8, "short": 32, "book": -1}[mode]
    size = lib.pancake_scale(book.handle, inp, n, samples, out, bound, detail)
    if size == -2:
        raise ValueError("Use each label exactly once")
    if not 0 <= size <= bound:
        raise RuntimeError(f"Large-stack verification failed ({size})")
    if stats is not None:
        stats.update(zip(("episodes", "lookups", "closings", "endings", "joins", "setups"), detail))
        stats["samples"] = samples
    return out[:size], "book" if samples < 0 else "scale"


def _alternative(p, alt, lib):
    n = len(p)
    if n <= 4096 or lib is None:
        return replay(p, alt)
    inp = (CInt * n).from_buffer(array("i", p))
    word = (CInt * len(alt)).from_buffer(array("i", alt))
    return bool(lib.pancake_scale_check(inp, n, word, len(alt)))


def lean_path() -> Path:
    if "PANCAKE_LEAN" in os.environ:
        return Path(os.environ["PANCAKE_LEAN"]).resolve()
    path = ROOT.parent / "lean" / ".lake/build/bin/certified"
    if path.is_file():
        return path
    raise FileNotFoundError("Build the Lean executable or set PANCAKE_LEAN to its path")


def _checked_input(data: Iterable[int]) -> list[int]:
    p = list(data)
    n = len(p)
    for x in p:
        if type(x) is not int or x < 0 or x >= n:
            raise ValueError("Labels must be integers between 0 and n-1")
    return p


def replay(p: Iterable[int], word: Iterable[int]) -> bool:
    """Check legal prefix lengths and the exact sorted final stack in Python."""
    stack = list(p)
    n = len(stack)
    if any(type(x) is not int for x in stack):
        return False
    for k in word:
        if type(k) is not int or not 2 <= k <= n:
            return False
        stack[:k] = stack[k - 1 :: -1]
    return stack == list(range(n))


@contextmanager
def lean_session():
    """Keep one Lean selector open for sequential requests within the block."""
    with subprocess.Popen(
        [str(lean_path()), "--batch"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True
    ) as proc:
        def query(p, words=()):
            line = "|".join(" ".join(map(str, row)) for row in [p, *words])
            if "\n" in line or "\r" in line:
                raise ValueError("Expected one stack per line")
            proc.stdin.write(line + "\n")
            proc.stdin.flush()
            reply = proc.stdout.readline()
            if not reply:
                raise RuntimeError("The Lean selector closed without an answer")
            return json.loads(reply)

        yield query
        proc.stdin.close()
        trailing = proc.stdout.read()
        if proc.wait():
            raise subprocess.CalledProcessError(proc.returncode, proc.args)
        if trailing:
            raise RuntimeError("Unexpected extra output from the Lean selector")


def _check_reply(p, cuts, lib):
    n = len(p)
    if not isinstance(cuts, list) or len(cuts) > cap(n):
        return False
    if lib is None or n < 128 or n > NATIVE_LIMIT:
        return replay(p, cuts)
    # Check types and full-width values before any conversion to C int.
    # Match the type and legality checks in replay() on the portable path.
    if not all(type(v) is int and 0 <= v < n for v in p):
        return False
    if not all(type(k) is int and 2 <= k <= n for k in cuts):
        return False
    # The existing independent array/tree checker is separate from both
    # Quick's interval replay and the Lean selector's tree implementation.
    inp = (CInt * n).from_buffer(array("i", p))
    word = (CInt * len(cuts)).from_buffer(array("i", cuts))
    return lib.pancake_scale_check(inp, n, word, len(cuts)) == 1


def _lean(p, words, session, lib=None):
    if session is None:
        with lean_session() as query:
            cuts = query(p, words)
    else:
        # Retain the original stack and lengths for independent verification
        # even if a caller-provided session mutates its arguments.
        cuts = session(p.copy(), [w.copy() for w in words])
    if cuts is None:
        raise ValueError("Use each label exactly once")
    if not _check_reply(p, cuts, lib):
        raise RuntimeError("Unexpected response from the Lean executable")
    return cuts


def sort(
    data: Iterable[int],
    mode="balanced",
    *,
    alternatives: Iterable[Iterable[int]] = _NO_ALTERNATIVES,
    certify=False,
    session=None,
    stats=None,
) -> list[int]:
    """Return a checked list of prefix lengths, without modifying the input.

    Invalid proposals are ignored. If the bounded beam misses, the tree
    traversal supplies a solution. Set certify=True to always pass through
    the Lean selector. Passing a session from lean_session() also requests
    certification and reuses the process. Mode "lean" skips native search entirely.
    Beyond 4096 elements the three search modes use the large-stack engine.
    Mode "quick" prioritizes latency, with sprint as fallback.
    Mode "array" favors shorter prefix lengths when applying flips to an array.
    Mode "scale" forces fast traversal, "book" follows the graph directly.
    """
    if (mode == "quick" and stats is None and alternatives is _NO_ALTERNATIVES
            and not certify and session is None):
        return quick(data)
    if mode not in ALL_MODES:
        raise ValueError(f"Unknown mode {mode}")
    return _run(_checked_input(data), mode, alternatives, certify, session, stats)


def quick(data: Iterable[int], /) -> list[int]:
    """Return a checked, bounded word. Equivalent to sort(data, "quick")."""
    p = _checked_input(data)
    n = len(p)
    lib = _load() if n <= NATIVE_LIMIT else None
    if lib is not None:
        pack, convert, allocate, bound, call = _layout(lib, n, True)
        if call is not None:
            inp = convert(pack(*p) if pack else array("i", p))
            out = allocate()
            size = call(inp, n, out, bound, None)
            if 0 <= size <= bound:
                return out[:size]
            if size == -2:
                raise ValueError("Use each label exactly once")
            if size not in (-1, -3):
                raise RuntimeError(f"Native check failed ({size})")
    return _run(p, "quick", fast_miss=True)


_portable_quick = quick


def _fallback(data, missed):
    # The bridge does not consume unsupported iterables. A real miss has
    # already attempted Quick, so start at the next policy.
    if missed:
        return _run(_checked_input(data), "quick", fast_miss=True)
    return _portable_quick(data)


if _direct is not None:
    quick = _direct.bind(_fallback)


def _run(p, mode, alternatives=_NO_ALTERNATIVES, certify=False, session=None, stats=None,
         *, fast_miss=False):
    n = len(p)
    lib = _load() if mode != "lean" and n <= NATIVE_LIMIT else None
    word, source = None, "unavailable"
    if lib is None:
        if len(set(p)) != n:
            raise ValueError("Use each label exactly once")
        if mode == "lean":
            source = "lean"
        if mode in ("quick", "array") and stats is not None:
            stats["quick_fallback"] = True
    elif (mode not in ("quick", "array") and n > BEAM_LIMIT) or mode in ("scale", "book"):
        word, source = _scaled(p, mode, lib, stats)
    else:
        # A miss in Quick retries the existing policy. A miss in that
        # policy, or a stack too large for it, takes the scale path.
        if fast_miss:
            mode = "sprint"
        while mode in ("quick", "array") or n <= BEAM_LIMIT:
            quick = mode in ("quick", "array")
            pack, convert, allocate, bound, call = _layout(lib, n, quick)
            if mode == "array":
                call = getattr(lib, "pancake_array", call)
            if call is not None:
                inp = convert(pack(*p) if pack else array("i", p))
                out = allocate()
                tag = CInt() if stats is not None else None
                ptr = ctypes.byref(tag) if tag is not None else None
                if quick:
                    size = call(inp, n, out, bound, ptr)
                else:
                    size = call(inp, n, MODES.index(mode), out, bound, ptr)
                if 0 <= size <= bound:
                    word = out[:size]
                    if stats is not None:
                        source = SOURCES[tag.value]
                        if quick:
                            stats["quick_fallback"] = False
                    break
                if size == -2:
                    raise ValueError("Use each label exactly once")
                if size not in (-1, -3):
                    raise RuntimeError(f"Native check failed ({size})")
            if not quick:
                break
            if stats is not None:
                stats["quick_fallback"] = True
            mode = "sprint"
        if word is None:
            try:
                word, source = _scaled(p, mode, lib, stats)
            except OSError:
                # The accelerator may have been installed without the tree.
                # A separately installed Lean executable can still solve it.
                pass
    used_lean = certify or session is not None or word is None
    if not used_lean and alternatives is _NO_ALTERNATIVES and stats is None:
        return word
    candidates = []
    limit = cap(n) if word is None else len(word)
    for proposal in alternatives:
        alt = list(proposal)
        if len(alt) <= limit and all(type(k) is int and 2 <= k <= n for k in alt):
            if used_lean:
                candidates.append(alt)
            elif _alternative(p, alt, lib):
                word, source, limit = alt, "external", len(alt)
    if used_lean:
        if word is not None:
            candidates.append(word)
        selected = _lean(p, candidates, session, lib)
        if word is not None and len(selected) > len(word):
            raise RuntimeError("The selector exceeded a checked proposal")
        if word != selected:
            source = "external" if selected in candidates else "lean"
        word = selected
    if stats is not None:
        stats.update(source=source, lean=used_lean, cap=cap(n), flips=len(word))
    return word


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=ALL_MODES, default="balanced")
    parser.add_argument("--certify", action="store_true", help="use the Lean selector")
    parser.add_argument(
        "--candidate",
        action="append",
        default=[],
        metavar="JSON",
        help="additional flip list, e.g. '[5,3]' (repeatable)",
    )
    parser.add_argument("--stats", action="store_true")
    parser.add_argument("labels", nargs="*", type=int)
    args = parser.parse_args()
    stats = {}
    try:
        extra = [json.loads(txt) for txt in args.candidate]
        if not all(isinstance(a, list) for a in extra):
            parser.error("Each candidate must be a JSON array")
        cuts = sort(args.labels, args.mode, alternatives=extra, certify=args.certify, stats=stats)
    except (ValueError, FileNotFoundError) as err:
        parser.error(str(err))
    print(json.dumps(dict(cuts=cuts, **stats) if args.stats else cuts))


if __name__ == "__main__":
    main()
