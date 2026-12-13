"""Optional flip-count comparison. The archived sorter remains unchanged."""

import sys
from compare import pr, replay
from opening import stronger
from finish import tiny


def best(p):
    p = list(p)
    n = len(p)
    if sorted(p) != list(range(n)):
        raise ValueError("Use labels 0 through n-1 once each")
    if n <= 9:
        paths = tiny(n)
        seq = []
        t = tuple(p)
        while paths[t]:
            k = paths[t]
            seq.append(k)
            t = t[:k][::-1] + t[k:]
    else:
        seq = min(stronger(p), pr.sort(p), key=len)
    replay(p, seq)
    assert n < 2 or 13 * len(seq) <= 21 * n - 7
    return seq


if __name__ == "__main__":
    print(best([int(x) for x in sys.argv[1:]]))
