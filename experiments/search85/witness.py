"""Check the two-block example without the solver or any external libraries."""

from pathlib import Path

if not __debug__:
    raise SystemExit("Enable assertions.")


def girth_at_least(graph, g):
    # For even g, a radius g/2-1 ball is a tree, including same-layer edges.
    assert g % 2 == 0
    for root in range(len(graph)):
        prev = {root: None}
        layer = [root]
        for j in range(g // 2 - 1):
            nxt = []
            for x in layer:
                for y in graph[x]:
                    if y == prev[x]:
                        continue
                    assert y not in prev, (root, x, y, j)
                    prev[y] = x
                    nxt.append(y)
            layer = nxt
        for x in layer:
            assert all(y == prev[x] or y not in prev for y in graph[x])


def main():
    a = list(map(int, Path(__file__).with_name("stack.txt").read_text().split()))
    n = len(a)
    assert sorted(a) == list(range(n))
    runs = []
    near = lambda x, y: (x - y) % n in (1, n - 1)
    for x in a:
        if runs and near(runs[-1][-1], x):
            runs[-1].append(x)
        else:
            runs.append([x])
    m = len(runs)
    assert [i for i, r in enumerate(runs) if len(r) > 1] == [42, 53]
    assert n == m + 2 and n == 10002
    names = [v for i in [0, 1, 11, 12, 22, 32, 42, 43, 53] for v in runs[i]]
    for x, y in [(0, 7), (0, 10), (1, 4), (2, 8), (3, 5)]:
        assert near(names[x], names[y])
    graph = [set() for _ in range(m)]

    def edge(x, y):
        assert x != y and y not in graph[x]
        graph[x].add(y)
        graph[y].add(x)

    for i in range(1, m):
        edge(i - 1, i)
    loc = {x: i for i, r in enumerate(runs) for x in r}
    for x in range(n):
        i, j = loc[x], loc[(x + 1) % n]
        if i != j:
            edge(i, j)
    assert sum(map(len, graph)) == 4 * m - 2
    girth_at_least(graph, 10)
    print(
        n,
        "pancakes,",
        m,
        "runs, original open key 0. Combined graph has girth at least 10.",
    )


if __name__ == "__main__":
    main()
