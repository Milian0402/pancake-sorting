"""Replay the uncovered-ladder strategy for k = 3..9 and check the accounting."""
def runs(p, n):
    adj = lambda a, b: (a - b) % n in (1, n - 1)
    rs = [[p[0]]]
    for x in p[1:]:
        (rs[-1].append(x) if adj(rs[-1][-1], x) else rs.append([x]))
    return rs
def nu(p, n):
    rs = runs(p, n); pos = {v: i for i, r in enumerate(rs) for v in r}
    F = sum(1 for v in range(n) if pos[v] != pos[v ^ 1]) // 2
    B = sum(1 for r in rs if any(pos[v] == pos[v ^ 1] for v in r))
    return 3 * F + 2 * B
def flip_runs(p, n, j):
    """reverse the prefix consisting of the top j runs (never-break)"""
    rs = runs(p, n); k = sum(len(r) for r in rs[:j]); return p[:k][::-1] + p[k:]
for k in range(3, 10):
    n = 2 * k + 2
    p = [0]
    for j in range(1, k + 1): p += [2 * j, 2 * j - 1]
    p += [2 * k + 1]
    nu0 = nu(p, n); flips = 0; debt = 0; peak = 0; log = []
    def do(j):
        global p, flips, debt, peak
        before = nu(p, n); p = flip_runs(p, n, j); flips += 1
        debt += 1 - (before - nu(p, n)); peak = max(peak, debt); log.append(debt)
    do(2); do(1)                       # create covered run [2,1,0]
    for _ in range(k - 1):             # absorb all remaining denied pairs, three flips each
        do(1); do(2); do(1)
    do(len(runs(p, n)) - 1)            # final join onto the singleton
    ok = (len(runs(p, n)) == 1) and flips <= nu0 - 2
    print(f"k={k} n={n}: flips={flips} budget={nu0-2} terminal={len(runs(p,n))==1} peak_debt={peak} final_debt={debt} {'OK' if ok else 'FAIL'}")
