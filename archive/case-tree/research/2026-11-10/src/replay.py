#!/usr/bin/env python3
"""Replay a flip word on a stack and annotate each flip (+1 glue, 0 waste, -1 break).
Usage: replay.py "perm" "flips" [blocksize]"""
import sys

def adj(a, b):
    return abs(a - b) == 1

def show(p, bs):
    # mark runs with brackets; show block index as letter if bs
    n = len(p)
    out = []
    i = 0
    ext = p + [n + 1]
    while i < n:
        j = i
        while j + 1 < n and adj(p[j], p[j + 1]):
            j += 1
        seg = p[i:j + 1]
        if len(seg) == 1:
            out.append(str(seg[0]))
        else:
            out.append("[" + (f"{seg[0]}..{seg[-1]}" if len(seg) > 2 else f"{seg[0]} {seg[1]}") + "]")
        i = j + 1
    s = " ".join(out)
    if adj(p[-1], n + 1):
        s += " ="
    return s

def main():
    p = [int(x) for x in sys.argv[1].split()]
    flips = [int(x) for x in sys.argv[2].split()]
    bs = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    n = len(p)
    waste = 0
    print(f"      start: {show(p, bs)}")
    for t, k in enumerate(flips, 1):
        ext = p + [n + 1]
        old = adj(ext[k - 1], ext[k])
        new = adj(ext[0], ext[k])
        d = int(new) - int(old)
        tag = {1: "+", 0: "0 WASTE", -1: "- BREAK"}[d]
        if d <= 0:
            waste += 1 - d
        info = ""
        if bs:
            info = f" top-block={(ext[0]-1)//bs} cut-block-above={(ext[k-1]-1)//bs} cut-below={(ext[k]-1)//bs if k < n else 'plate'}"
        p = p[:k][::-1] + p[k:]
        print(f"{t:3d} flip {k:3d} {tag:8s}{info}\n      {show(p, bs)}")
    print("sorted:", p == sorted(p), "flips:", len(flips), "waste:", waste)

main()
