#!/usr/bin/env python3
"""Explicit sorting word for the stack S_k = k shifted copies of (1 3 5 2 4), of length floor(11k/2).
Verifies it by replay for k = 1..KMAX."""
import sys

def stack(k):
    return [5 * i + v for i in range(k) for v in (1, 3, 5, 2, 4)]

def word(k):
    w = [3, 5, 4, 3, 2]                      # first block: 5 flips, head [1..6] with 1 on top
    done = 1                                 # blocks fully merged into the head
    while done + 2 <= k:                     # two more blocks for 11 flips (one wasted)
        h = 5 * done + 1                     # current head is [1..h], 1 on top
        w += [h + 5, 3, 5, 4, 3, 2, h + 7, h + 9, h + 8, h + 7, h + 6]
        done += 2
    if done < k:                             # one block left: one wasted flip plus 5
        h = 5 * done + 1
        w += [h, h + 2, h + 4, h + 3, h + 2, h + 1]
    return w

def apply(p, w):
    for c in w:
        p = p[:c][::-1] + p[c:]
    return p

kmax = int(sys.argv[1]) if len(sys.argv) > 1 else 300
bad = 0
for k in range(1, kmax + 1):
    w = word(k)
    ok = apply(stack(k), w) == list(range(1, 5 * k + 1))
    exp = (11 * k) // 2
    if not ok or len(w) != exp:
        bad += 1
        print("FAIL k=%d sorted=%s len=%d expected=%d" % (k, ok, len(w), exp))
print("checked k=1..%d, failures: %d" % (kmax, bad))
print("k=4 word:", " ".join(map(str, word(4))))
