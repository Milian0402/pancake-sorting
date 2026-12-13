#!/usr/bin/env python3
"""Generate direct sums of a gadget. Usage: fam.py "1 7 5 3 6 4 2" kmax"""
import sys
g = [int(x) for x in sys.argv[1].split()]
kmax = int(sys.argv[2])
kmin = int(sys.argv[3]) if len(sys.argv) > 3 else 1
s = len(g)
for k in range(kmin, kmax + 1):
    out = []
    for i in range(k):
        out += [x + s * i for x in g]
    print(" ".join(map(str, out)))
