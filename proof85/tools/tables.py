"""Create the endgame and exception lookup pages."""

from collections import defaultdict

import pages as pm


def rows(name):
    for line in (pm.INPUT / (name + ".txt")).read_text().split("\n"):
        if not line:
            continue
        yield [tuple(ord(x) - 65 for x in s) for s in line.split(",")]


def encoded(seq):
    return int.from_bytes(bytes(seq), "little")


def hashed(d, name):
    mod = 2305843009213693951

    def key(seq, b):
        x = 1
        for y in seq:
            x = (b * x + y) % mod
        return x

    b = next(b for b in range(1000003, 1000256) if len({key(seq, b) for seq in d}) == len(d))
    pm.store(
        {key(k, b): v for k, v in d.items()},
        name + "data",
        post=f"def {name}Key (ns : Row) := ns.foldl (fun x y => ({b}*x+y)%{mod}) 1",
    )


# The keys are only hints. A different page at any lookup must still prove the goal.
def tabulate(d):
    # Two packed arrays avoid a node per command.
    # This lookup only selects hints, never discharges a proof.
    B = 32768
    M = 131072
    P = 2305843009213693951

    def code(k, b):
        x = 1
        for y in k:
            x = (b * x + y) % P
        return x

    for b in range(1000003, 1000256, 2):
        groups = defaultdict(list)
        for k, v in d.items():
            z = code(k, b)
            groups[z % B].append((z // B % M, v))
        if all(len({x for x, v in g}) == len(g) for g in groups.values()):
            break
    else:
        raise ValueError("no table")
    slots = [0] * M
    offset = [0] * B
    for j, g in sorted(groups.items(), key=lambda z: -len(z[1])):
        for step in range(65536):
            if all(slots[(x + step) % M] == 0 for x, v in g):
                break
        else:
            raise ValueError("no displacement")
        for x, v in g:
            assert 0 < v + 1 < 1 << 24
            slots[(x + step) % M] = v + 1
        offset[j] = step
    print("menu", len(d), b, max(offset))

    def pages(cells, width):
        data = b"".join(x.to_bytes(width, "little") for x in cells)
        return {i // 1024: encoded(data[i : i + 1024]) for i in range(0, len(data), 1024)}

    pm.store(pages(offset, 2), "shifts")
    # 256 four-byte cells per page, so no cell ever straddles a boundary.
    pm.store(
        pages(slots, 4),
        "menudata",
        pre="import Direct.Shifts",
        post=f"""def menuKey (ns : Row) : Nat :=
  let v := ns.foldl (fun x y => ({b}*x+y)%{P}) 1
  let i := v%{B}
  let d := ((shifts.get (i/512)) >>> (16*(i%512)))%65536
  (v/{B}+d)%{M}
def pickMenu (i : Nat) : Nat :=
  (((menudata.get (i/256)) >>> (32*(i%256)))%4294967296)-1""",
    )


def write():
    pm.routes()
    d = {}
    for key, *ws in rows("rescue"):
        assert key[0] == len(ws) and key not in d
        d[key] = encoded(u for w in ws for u in (len(w), *w))
    hashed(d, "save")
    d = {}
    for k, w in rows("angles"):
        assert k not in d
        d[k] = encoded((len(w), *w))
    hashed(d, "angle")
    d = {}
    for k, (a, x, y) in rows("choice"):
        assert k not in d
        d[k] = a + 256 * (94 * x + y)

    tabulate(d)
    d = {}
    for i, ((u, w, k), f, c) in enumerate(rows("compact")):
        d[i] = encoded((u, w, k, len(f), len(c), *f, *c))
    pm.store(d, "ruledata")
