from ctypes import CDLL, POINTER, c_int
from pathlib import Path
from functools import lru_cache


@lru_cache(maxsize=1)
def lib():
    f = CDLL(str(Path(__file__).with_name("beam.so"))).beam
    f.argtypes = [POINTER(c_int), c_int, c_int, c_int, c_int, POINTER(c_int)]
    return f


def attempt(p, cap, width=8, seed=12):
    n = len(p)
    if n < 2:
        return []
    out = (c_int * (cap + 1))()
    d = lib()((c_int * n)(*p), n, cap, width, seed, out)
    if d < 0:
        return None
    return list(out[:d])


def bound(n):
    return 0 if n < 2 else (21 * n - 10) // 13


def validate(data):
    a = list(data)
    if any(type(x) is not int for x in a) or sorted(a) != list(range(len(a))):
        raise ValueError("Expected every integer from 0 to n-1 once.")
    return a


def replay(p, word):
    a = list(p)
    for k in word:
        if not (type(k) is int and 2 <= k <= len(a)):
            raise ArithmeticError("Invalid prefix")
        a[:k] = a[:k][::-1]
    if a != list(range(len(a))):
        raise ArithmeticError("Unsorted result")


def opening(p):
    """Fixed lower first target. Explore both choices at each later step."""
    n = len(p)

    def visit(a, depth):
        if depth == 5:
            return []
        x = a[0]
        top_block = (a[1] - x) % n in (1, n - 1)
        js = sorted((a.index((x + 1) % n), a.index((x - 1) % n)), reverse=True)
        for k in js if depth else js[:1]:
            if k < 2 or (a[k] - a[k - 1]) % n in (1, n - 1):
                continue
            if top_block or (k + 1 < n and (a[k + 1] - a[k]) % n in (1, n - 1)):
                return [k]
            sub = visit(a[:k][::-1] + a[k:], depth + 1)
            if sub is not None:
                return [k] + sub
        return None

    return visit(p, 0)


@lru_cache(maxsize=1)
def reference():
    import sys

    sys.path.insert(0, str(Path(__file__).resolve().parent / "base"))
    import sort21

    return sort21


def fallback(data):
    """Conditional 21/13 guarantee, without native search."""
    p = validate(data)
    if len(p) < 2:
        return []
    engine = reference()
    n = len(p)
    if n <= 9:
        key = tuple(p)
        table = engine.finish.tiny(n)
        answer = []
        while table[key]:
            k = table[key]
            answer.append(k)
            key = key[:k][::-1] + key[k:]
    elif n >= 12 and engine.numbers(p)[1] == 0:
        moves = opening(p)
        if moves is None:
            raise ArithmeticError("Opening failed")
        q = engine.apply(p, moves)
        s, b, w = engine.numbers(q)
        if b < 1 or s + b < 7 or 21 * n - w - 13 * len(moves) < 5:
            raise ArithmeticError("Opening margin")
        from suffix import suffix

        tail = suffix(q)
        if 13 * len(tail) > w - 5:
            raise ArithmeticError("Suffix margin")
        answer = engine.shorten(moves + tail)
    else:
        answer = engine.certified(p)
    if len(answer) > bound(n):
        raise ArithmeticError("Budget exceeded")
    replay(p, answer)
    return answer


def fast(data, width=12, *, stats=None):
    """Try a short compiled plan, then use the bounded Python algorithm if needed."""
    p = validate(data)
    n = len(p)
    if n < 2:
        return []
    if not 1 <= width <= 512:
        raise ValueError("Use width 1 through 512")
    cap = bound(n)
    try:
        seq = attempt(p, cap, width)
    except OSError:
        seq = None
    if seq is None:
        if stats is not None:
            stats["fallback"] += 1
        return fallback(p)
    if len(seq) > cap:
        raise ArithmeticError("Candidate exceeds cap")
    replay(p, seq)
    return seq


@lru_cache(maxsize=1)
def benchmark_pr():
    import sys

    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
    from pancake_13_8_sorter import StandaloneSorter

    return StandaloneSorter()


def dual(data, width=32, *, stats=None):
    """Search the original and inverse at two widths. No PR comparison."""
    p = validate(data)
    if len(p) < 2:
        return []
    inv = [0] * len(p)
    for i, x in enumerate(p):
        inv[x] = i
    choices = []
    for w in dict.fromkeys((12, width)):
        choices.append(fast(p, w, stats=stats))
        choices.append(fast(inv, w, stats=stats)[::-1])
    seq = min(choices, key=len)
    replay(p, seq)
    return seq


def fewer(data, width=32):
    """Compare fast forward and inverse searches, the bounded solver and PR."""
    p = validate(data)
    n = len(p)
    if n < 2:
        return []
    engine = reference()
    if n <= 9:
        key = tuple(p)
        table = engine.finish.tiny(n)
        word = []
        while table[key]:
            k = table[key]
            word.append(k)
            key = key[:k][::-1] + key[k:]
        replay(p, word)
        return word
    choices = [dual(p, width), fallback(p), benchmark_pr().sort(p)]
    seq = min(choices, key=len)
    replay(p, seq)
    return seq


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(
        description="Prefix reversals sorting distinct labels 0 through n-1"
    )
    parser.add_argument("p", nargs="+", type=int)
    parser.add_argument(
        "--mode", choices=["fast", "dual", "fewer", "fallback"], default="fast"
    )
    a = parser.parse_args()
    print(
        {"fast": fast, "dual": dual, "fewer": fewer, "fallback": fallback}[a.mode](a.p)
    )
