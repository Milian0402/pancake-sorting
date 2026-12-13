"""Replay PR 72's Theorem 2.1 algorithm on every signed stack of m <= MAXM pancakes.

Physical state: list of signed pancakes (label 1..m, sign +-1), top first.
Atoms are recomputed after every flip as maximal compatible runs among the
unfrozen pancakes; the frozen suffix is the longest bottom segment +j..+m.
Checks: every flip cuts at an atom boundary (never inside a compatible run),
total flips <= 2m, final state is the identity.
"""
import itertools, sys

def is_bond(a, b):
    # a above b, both (label, sign)
    return (a[1] == 1 and b[1] == 1 and b[0] == a[0] + 1) or \
           (a[1] == -1 and b[1] == -1 and a[0] == b[0] + 1)

def frozen_start(P):
    m = len(P)
    j = m  # index in P where frozen suffix starts (P[j:] frozen)
    while j > 0 and P[j-1] == (m - (len(P) - j), 1):
        j -= 1
    return j

def atoms(P, fz):
    """List of (start, end_exclusive, lo, hi, sign) for maximal runs in P[:fz]."""
    out = []
    i = 0
    while i < fz:
        k = i
        while k + 1 < fz and is_bond(P[k], P[k+1]):
            k += 1
        seg = P[i:k+1]
        lo = min(x[0] for x in seg); hi = max(x[0] for x in seg)
        out.append((i, k+1, lo, hi, seg[0][1] if len(seg) == 1 else (1 if seg[0][0] < seg[-1][0] else -1)))
        i = k + 1
    return out

def flip(P, k, log):
    """Prefix reversal of the first k pancakes; record legality."""
    if k <= 0 or k > len(P):
        raise ValueError("bad cut")
    if k < len(P) and is_bond(P[k-1], P[k]):
        log.append("SPLIT")
    return [(x[0], -x[1]) for x in reversed(P[:k])] + P[k:]

def run(P0):
    P = list(P0); m = len(P); flips = 0; log = []
    while True:
        fz = frozen_start(P)
        if fz == 0:
            break
        A = atoms(P, fz)
        r = len(A)
        # labels: rank in target order among active atoms
        order = sorted(range(r), key=lambda i: A[i][2])
        rank = {i: order.index(i) + 1 for i in range(r)}   # atom index -> label
        pos_of = {rank[i]: i for i in range(r)}            # label -> atom index
        sign = {rank[i]: A[i][4] for i in range(r)}
        if r == 1:
            if sign[1] == -1:
                P = flip(P, A[0][1], log); flips += 1
            continue
        if sign[r] == 1:
            # Reduction I: flip through +r, then flip whole active word
            a = A[pos_of[r]]
            P = flip(P, a[1], log); flips += 1
            P = flip(P, fz, log); flips += 1
            continue
        positives = [k for k in range(1, r+1) if sign[k] == 1]
        if positives:
            k = max(positives)
            ak = A[pos_of[k]]; ak1 = A[pos_of[k+1]]
            assert sign[k+1] == -1
            if ak[0] < ak1[0]:
                # +k above -(k+1): flip through -(k+1), then prefix before -k
                P = flip(P, ak1[1], log); flips += 1
                A2 = atoms(P, fz)   # targets live in the original active region
                # locate atom containing label k's pancakes (value interval ak[2..3])
                tgt = [a for a in A2 if a[2] <= ak[2] <= a[3]][0]
                P = flip(P, tgt[0], log); flips += 1
            else:
                # -(k+1) above +k: flip through +k, then prefix before +(k+1)
                P = flip(P, ak[1], log); flips += 1
                A2 = atoms(P, fz)   # targets live in the original active region
                tgt = [a for a in A2 if a[2] <= ak1[2] <= a[3]][0]
                P = flip(P, tgt[0], log); flips += 1
            continue
        # all negative
        labels_in_stack = [rank[i] for i in range(r)]
        if labels_in_stack == list(range(1, r+1)):
            # exceptional: (F_r F_{r-1}) r times
            for _ in range(r):
                P = flip(P, fz, log); flips += 1
                A2 = atoms(P, fz)   # original active word; atoms may have merged
                P = flip(P, A2[-1][0], log); flips += 1
            continue
        # find i with -(i+1) above -i
        found = None
        for i in range(1, r):
            if A[pos_of[i+1]][0] < A[pos_of[i]][0]:
                found = i; break
        assert found is not None
        i = found
        ai1 = A[pos_of[i+1]]; ai = A[pos_of[i]]
        P = flip(P, ai1[1], log); flips += 1
        A2 = atoms(P, fz)   # targets live in the original active region
        tgt = [a for a in A2 if a[2] <= ai[2] <= a[3]][0]
        P = flip(P, tgt[0], log); flips += 1
    ok = (P == [(i, 1) for i in range(1, m+1)])
    return flips, ok, ("SPLIT" in log)

MAXM = int(sys.argv[1]) if len(sys.argv) > 1 else 6
for m in range(1, MAXM + 1):
    worst = 0; bad = 0; splits = 0; total = 0; argmax = None
    for perm in itertools.permutations(range(1, m+1)):
        for signs in itertools.product((1, -1), repeat=m):
            P0 = list(zip(perm, signs))
            fl, ok, sp = run(P0)
            total += 1
            if not ok: bad += 1
            if sp: splits += 1
            if fl > worst: worst, argmax = fl, P0
    print(f"m={m}: states={total} max_flips={worst} (2m={2*m}) failures={bad} splits={splits} worst_at={argmax}")
