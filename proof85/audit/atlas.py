"""Cross-check every inverse prediction and every offset in the ticket stream.

The ordinary and local validators check payoff and branch completeness.
This verifier reconstructs the observation at each query independently,
reads the actual Lean cell literals, and executes the inverse instructions.
"""

import re
import sys
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ValueError(message)


def parse_cells(path):
    saved = {}

    def node(words):
        t = next(words)
        if t != "(":
            return saved[t]
        tag = next(words)
        if tag == "split":
            result = node(words), node(words)
        else:
            require(tag == "leaf", "bad cell expression")
            result = int(next(words))
        require(next(words) == ")", "unbalanced expression")
        return result

    def parse(text):
        pieces = iter(text.replace("(", " ( ").replace(")", " ) ").split())
        value = node(pieces)
        require(next(pieces, None) is None, "trailing token")
        return value

    for line in path.read_text().splitlines():
        if line.startswith("def cells"):
            left, right = line.split(" := ")
            saved[left.split()[1]] = parse(right)
        if line.startswith("def atlas :"):
            found = re.fullmatch(r"def atlas : Atlas := ⟨(\d+), (\d+), (.*)\.read⟩", line)
            require(found, "bad atlas")
            n, fuel, expr = found.groups()
            return int(n), int(fuel), parse(expr)
    raise ValueError("atlas missing")


def read(table, index):
    while isinstance(table, tuple):
        table = table[index & 1]
        index >>= 1
    return table


def digits(data, i, n=1):
    if i < 0 or i + n > len(data):
        raise ValueError("reference outside stream")
    return sum((data[i + j] - 33) * 94**j for j in range(n))


def audit(folder):
    slots, fuel, table = parse_cells(folder / "Direct" / "Cells.lean")
    count = re.search(r"def pathCount := (\d+)", (folder / "Direct" / "LocalPlan.lean").read_text())
    require(count and int(count[1]) == slots + 1, "wrong exclusion coefficient")
    raw = (folder / "gain.txt").read_bytes()
    tickets = (folder / "tickets.txt").read_bytes()
    for data in (raw, tickets):
        require(min(data) >= 33 and max(data) <= 126, "invalid encoding")
    names = [digits(raw, 9 + 8 * i, 8) for i in range(digits(raw, 0, 3))]
    base = 9 + 8 * len(names)
    seen, visited = set(), set()
    queries = successes = moves = consumed = 0

    def verify(row, pairs, new, t):
        nonlocal queries, moves
        queries += 1
        j = digits(tickets, t, 2)
        n = digits(tickets, t + 2)
        require(j < slots and n <= fuel, "slot or fuel out of range")
        seen.add(j)
        idx = j + 1
        old = []
        order = {x: i for i, x in enumerate(row) if x}
        for z in range(n + 1):
            require(idx, "stopped before the ticket ended")
            visited.add(idx)
            v = read(table, idx)
            b = (v >> 3) & 31
            if not z:
                require(v % 4 == new % 4, "wrong initial direction")
                y = new // 4
            else:
                y = names[digits(tickets, t + 3 + 2 * (z - 1), 2)]
                x = old[b] if b < len(old) else old[0]
                allowed = [
                    (y, x) in pairs,
                    (x, y) in pairs,
                    order.get(y, -2) + 1 == order[x],
                    order.get(y, -2) == order[x] + 1,
                ]
                require(allowed[v % 4], "step lacks a visible contact")
            require(y in order, "unknown endpoint")
            rank = 2 * sum(order[q] < order[y] for q in old) + int(y in old)
            idx = (v >> (8 + 16 * rank)) & 65535 if v & 4 else v >> 8
            old.insert(0, y)
            moves += 1
        require(not idx and old[0] == 1, "ticket did not recover its origin")
        return t + 3 + 2 * n

    def visit(row, pairs, pc, t):
        nonlocal successes, consumed
        start = base + pc
        op = digits(raw, start)
        if op == 0:
            successes += 1
            require(t == 0, "ticket on a terminal record")
            return
        require(t == consumed, "ticket is not at its preorder address")
        require(op in (1, 2), "unknown instruction")
        new = names[digits(raw, start + 1, 2)]
        parent, d = divmod(new, 4)
        rel = verify(row, pairs, new, t)
        ptr = start + 3 + int(op == 2)
        arity = digits(raw, ptr, 2)
        consumed = rel + 5 * arity
        kids = []
        if op == 2:
            k = digits(raw, start + 3)
            require(row[k] == 0 and d in (2, 3), "bad physical neighbor")
            kids.append((row[:k] + row[k + 1 :], pairs))
            i = k + int(d == 3)
            kids.append((row[:i] + [new] + row[i:], pairs))
        else:
            require(d in (0, 1), "bad cycle neighbor")
            denied = {parent}
            for a, b in pairs:
                if d:
                    a, b = b, a
                denied.add(b)
                if b == parent:
                    denied.add(a)

            def link(y):
                return pairs | {((y, parent) if d else (parent, y))}

            kids.extend((row, link(y)) for y in row if y and y not in denied)
            kids.extend(
                (row[:i] + [0, new] + row[i:], link(new)) for i, q in enumerate(row) if not q
            )
        require(len(kids) == arity, "incorrect branch count")
        for j, (next_row, next_pairs) in enumerate(kids):
            next_pc = digits(raw, ptr + 2 + 5 * j, 5)
            require(next_pc < pc, "back edge")
            visit(next_row, next_pairs, next_pc, digits(tickets, rel + 5 * j, 5))

    visit([0, 1, 0], set(), digits(raw, 3, 5), 0)
    require(consumed == len(tickets) and len(seen) == slots, "unused tickets or slots")
    print(
        f"Verified {queries} queries and {successes} terminals, "
        f"{slots} slots, {len(visited)} cells, {moves} inverse steps."
    )


if __name__ == "__main__":
    audit(Path(sys.argv[1]))
