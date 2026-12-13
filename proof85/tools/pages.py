"""Pack the certificate text as pure Lean naturals, 1024 bytes per page.

Page offsets are only suggestions to the proof. Hashes and table contents
are never evidence for a theorem. Lean checks the indicated choice against
the full symbolic state.
"""

from pathlib import Path

INPUT = Path(__file__).resolve().parents[1] / "lean"
OUT: Path | None = None


def store(d, name, pre="import Pancakes.Packed", post=""):
    assert OUT is not None, "Call through prepare.py"
    # Look up by successive low bits. Split declarations before they get large.
    code = [pre, "namespace Pancakes.Packed", "open Pages"]
    cnt = 0

    def tree(rows):
        nonlocal cnt
        if not rows:
            return "(page 0)"
        if len(rows) == 1:
            return f"(page 0x{next(iter(rows.values())):x})"
        lo = tree({x // 2: v for x, v in rows.items() if not x % 2})
        hi = tree({x // 2: v for x, v in rows.items() if x % 2})
        term = f"(node {lo} {hi})"
        if len(term) < 47000 and (not name.endswith("names") or len(rows) <= 256):
            return term
        cnt += 1
        label = name + str(cnt)
        code.append(f"def {label} : Pages := {term}")
        return label

    root = tree(d)
    code.append(f"def {name} : Pages := {root}")
    if post:
        code.append(post)
    code.append("end Pancakes.Packed")
    (OUT / "Direct" / (name.capitalize() + ".lean")).write_text("\n".join(code) + "\n")
    print(name, len(d), cnt)


def gen(filename, target, root):
    data = (INPUT / (filename + ".txt")).read_bytes()
    i = 0

    def number(n=1):
        nonlocal i
        x = sum((data[i + k] - 33) * 94**k for k in range(n))
        i += n
        return x

    def word():
        n = number()
        return [number(2) for _ in range(number(2))] if n == 93 else [number() for _ in range(n)]

    addr = {}
    stream = bytearray()
    while i < len(data):
        pos = i
        op = number()
        a = []
        b = []
        ids = []
        if op == 0:
            a = word()
        elif op == 2:
            a = [number(2), number()]
        elif op == 3:
            a = word()
            b = word()
        elif op == 4:
            a = word()
        else:
            assert op == 1
        if op >= 2:
            ids = [addr[number(5)] for _ in range(number(2))]
        assert max(len(a), len(b), len(ids)) < 256
        c = op + (len(a) << 3) + (len(b) << 11) + (len(ids) << 19)
        blob = (
            c.to_bytes(4, "little") + bytes(a + b) + b"".join(x.to_bytes(4, "little") for x in ids)
        )
        assert len(blob) <= 1024
        if len(stream) % 1024 + len(blob) > 1024:
            stream.extend(bytes(-len(stream) % 1024))
        addr[pos] = len(stream)
        stream += blob
    assert i == len(data)
    store(
        {
            i // 1024: int.from_bytes(stream[i : i + 1024], "little")
            for i in range(0, len(stream), 1024)
        },
        target,
        post=f"def {target}Root := {addr[root]}",
    )
    print(filename, len(addr), addr[root], len(stream))
    return addr[root]


def routes():
    d = {}
    for line in (INPUT / "routes.txt").read_text().strip("\n").split("\n"):
        p, *ws = ([ord(x) - 65 for x in s] for s in line.split(","))
        assert 2 * len(p) == len(ws)
        d[tuple(p)] = int.from_bytes(bytes(u for w in ws for u in (len(w), *w)), "little")
    mod = max(32749, len(d) ** 2 // 8 + 401)

    def key(seq, b):
        x = 1
        for y in seq:
            x = (b * x + y) % mod
        return x

    b = next(b for b in range(69, 10000) if len({key(seq, b) for seq in d}) == len(d))
    store(
        {key(k, b): v for k, v in d.items()},
        "endsdata",
        post=f"def fingerprint (ns : Row) := ns.foldl (fun x y => ({b}*x+y)%{mod}) 1",
    )
