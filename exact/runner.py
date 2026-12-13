"""Two ways to obtain a shortest solution, with the same prefix convention."""

import ctypes
from functools import lru_cache
import json
from pathlib import Path
import subprocess
import threading

BUILD = Path(__file__).resolve().parent / ".build"
LEAN = BUILD / "exact"
NATIVE_LIMIT = 32
Byte = ctypes.c_ubyte
Buffer = ctypes.POINTER(Byte)
Output = Byte * (2 * NATIVE_LIMIT)


def _line(items):
    return " ".join(map(str, items))


def _query(option, payload):
    if not LEAN.is_file():
        raise FileNotFoundError("Run make -C exact from the repository root")
    reply = subprocess.run(
        [LEAN, option], input=payload + "\n", text=True, stdout=subprocess.PIPE, check=True
    )
    return json.loads(reply.stdout)


def _main_thread():
    if threading.current_thread() is not threading.main_thread():
        raise RuntimeError("The embedded Lean runtime requires the main thread")


@lru_cache(maxsize=2)
def _load(checked):
    name = "checked32.so" if checked else "exact32.so"
    if not (BUILD / name).is_file():
        target = "checked" if checked else "native"
        raise FileNotFoundError(f"Run make -C exact {target} from the repository root")
    # Keep the GIL for the embedded Lean runtime. The proposal-only library
    # has no persistent state and can be called from multiple threads.
    if checked:
        _main_thread()
        lib = ctypes.PyDLL(str(BUILD / name))
        lib.ready32.argtypes = []
        lib.ready32.restype = ctypes.c_int
        if lib.ready32() != 1:
            raise RuntimeError("Lean initialization failed")
        lib.check32.argtypes = [Buffer, ctypes.c_int, Buffer, ctypes.c_int]
        lib.check32.restype = ctypes.c_int
        run = lib.checked32
    else:
        lib = ctypes.CDLL(str(BUILD / name))
        run = lib.exact32
    run.argtypes = [Buffer, ctypes.c_int, Buffer, ctypes.c_uint64]
    run.restype = ctypes.c_int
    return lib, run


def _buffer(items):
    return (Byte * len(items)).from_buffer_copy(bytes(items))


def _native(p, limit, checked):
    if checked:
        _main_thread()
    n = len(p)
    if n > NATIVE_LIMIT:
        raise ValueError("The accelerator handles at most 32 labels. Use mode='lean' for more.")
    for x in p:
        if type(x) is not int or not 0 <= x < n:
            raise ValueError("Expected each integer from 0 to n-1 once")
    if type(limit) is not int or not 0 <= limit < (1 << 64):
        raise ValueError("Expected an unsigned 64-bit node budget")
    _, run = _load(checked)
    out = Output()
    d = run(_buffer(p), n, out, limit)
    if d == -2:
        raise TimeoutError("The search node budget was exhausted")
    if d == -3:
        raise ValueError("Expected each integer from 0 to n-1 once")
    if d == -6:
        raise RuntimeError("Lean rejected the proposed answer")
    if not 0 <= d <= 2 * n:
        raise RuntimeError(f"Unexpected native result {d}")
    return out[:d]


def proposal(data, *, limit=0):
    """Call the C++ search alone for benchmarks. This skips Lean verification."""
    return _native(list(data), limit, False)


def sort(data, *, mode="lean", limit=0):
    """Return a shortest list of prefix lengths for a top-first permutation.

    Lean search handles every size. The optional checked mode uses the native
    accelerator up to 32 pancakes and submits the result to the Lean checker.
    A positive limit bounds native search nodes only. Exhaustion raises
    TimeoutError without returning a partial word. Zero means no limit.
    """
    p = list(data)
    if mode == "checked":
        return _native(p, limit, True)
    if mode != "lean":
        raise ValueError(f"Unknown mode {mode!r}")
    if type(limit) is not int or limit != 0:
        raise ValueError("A node budget requires mode='checked'")
    if any(type(x) is not int or not 0 <= x < len(p) for x in p):
        raise ValueError("Expected each integer from 0 to n-1 once")
    result = _query("--batch", _line(p))
    if result is None:
        raise ValueError("Expected each integer from 0 to n-1 once")
    return result


def verify(data, word, *, mode="lean"):
    """Check that the stack is valid, the word sorts it and no shorter word can."""
    p, cs = list(data), list(word)
    n = len(p)
    if mode not in ("lean", "checked"):
        raise ValueError(f"Unknown mode {mode!r}")
    if mode == "checked" and n > NATIVE_LIMIT:
        raise ValueError("Use mode='lean' to check more than 32 labels")
    if any(type(x) is not int or not 0 <= x < n for x in p):
        return False
    if len(cs) > 2 * n or any(type(k) is not int or not 2 <= k <= n for k in cs):
        return False
    if mode == "lean":
        return _query("--verify", _line(p) + "|" + _line(cs)) is True
    _main_thread()
    lib, _ = _load(True)
    return lib.check32(_buffer(p), n, _buffer(cs), len(cs)) == 1


def proof(p, cs):
    """Emit a kernel-checkable theorem. Checking the file can be expensive."""
    p, cs = list(p), list(cs)
    if not all(type(x) is int and x >= 0 for x in p + cs):
        raise ValueError("Expected natural numbers")
    return f"""import ExactPancake

namespace StackWitness
open ExactPancake
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def stack : Row := {p}
def word : Row := {cs}

theorem shortest :
    stack.Perm (List.range {len(p)}) ∧ Shortest {len(p)} stack word ∧
    word.length = {len(cs)} := by
  rw [← verify_iff]
  decide +kernel

#print axioms shortest
end StackWitness
"""
