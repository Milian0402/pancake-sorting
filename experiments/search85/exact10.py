"""Finite ingredients for the ten-flip lower and upper bounds in obstruction.md."""

from pathlib import Path
import witness

if not __debug__:
    raise SystemExit("Enable assertions.")
a = list(map(int, Path(__file__).with_name("stack.txt").read_text().split()))
n = len(a)
position = {x: i for i, x in enumerate(a)}


def near(x, y):
    return abs(x - y) in (1, n - 1)


def active_sets():
    m = n - 2
    run = {x: i - int(i > 42) - int(i > 54) for i, x in enumerate(a)}
    red = [set() for _ in range(m)]
    graph = [set() for _ in range(m)]
    for i in range(n):
        u, v = run[i], run[(i + 1) % n]
        if u != v:
            red[u].add(v)
            red[v].add(u)
    for i in range(m):
        graph[i] = red[i] | {j for j in (i - 1, i + 1) if 0 <= j < m}
    core = {0, 42, 53}

    def cycles(path):
        for x in graph[path[-1]]:
            if x == path[0] and len(path) >= 3:
                yield frozenset(path)
            elif x not in path and len(path) < 12:
                yield from cycles(path + [x])

    def extend(s):
        if len(s) > 12:
            return
        t = sum(len(red[x] & s) for x in s) // 2
        if len(s) == 2 * t - 2 and len(s) in (10, 12) and all(red[x] & s for x in s):
            yield s
        if len(s) < 12:
            for x in set().union(*(graph[v] for v in s)) - s:
                yield from extend(s | {x})

    cs = {s for v in core for s in cycles([v]) if len(s | core) <= 12}
    left = {u for s in cs for u in extend(s | core)}
    assert not left
    print(
        len(cs),
        "eligible cycle vertex sets,",
        len(left),
        "possible active sets with two setup flips.",
    )


def single_setup():
    def at(j, moves):
        for k in reversed(moves):
            if j < k:
                j = k - 1 - j
        return a[j]

    def visit(moves, margin):
        if len(moves) >= 9:
            return
        x = at(0, moves)
        b = near(x, at(1, moves))
        for y in ((x + 1) % n, (x - 1) % n):
            j = position[y]
            for k in moves:
                if j < k:
                    j = k - 1 - j
            if j <= 1 or near(at(j - 1, moves), y):
                continue
            c = j + 1 < n and near(y, at(j + 1, moves))
            z = margin + 3 * (b + c)
            assert z < 0, (moves, j)
            visit(moves + [j], z)

    for k in range(2, n + 1):
        if k == n or not near(a[k - 1], a[k]):
            visit([k], -5)
    print("No paying episode with one setup flip through nine flips.")


def play():
    def counts(p):
        cuts = [0] + [j for j in range(1, n) if not near(p[j - 1], p[j])] + [n]
        s = sum(b == a + 1 for a, b in zip(cuts, cuts[1:]))
        return s, len(cuts) - 1 - s

    word = [2192, 2147, 6300, 7066, 9451, 6329, 8241, 1737, 33, 1747]
    s, b = counts(a)
    p = a.copy()
    for k in word:
        assert 2 <= k <= n and (k == n or not near(p[k - 1], p[k]))
        p[:k] = reversed(p[:k])
    u, v = counts(p)
    r = 8 * (s - u) + 11 * (b - v) - 5 * len(word)
    assert r >= 0 and s + b > u + v
    print("Ten-flip witness", word, "counts", (s, b), "to", (u, v), "slack", r)


if __name__ == "__main__":
    witness.main()
    play()
    active_sets()
    single_setup()
