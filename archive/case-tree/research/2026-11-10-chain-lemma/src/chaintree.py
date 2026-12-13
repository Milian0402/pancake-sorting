"""Print every maximal glue-only chain of a cyclic stack (top first), with published units."""
import sys
def adj(a, b, n): return (a - b) % n in (1, n - 1)
def chains(p, n, acc, path, out):
    te = 0
    while te + 1 < n and adj(p[te], p[te + 1], n): te += 1
    if te == n - 1: out.append((acc, path, list(p), 'done')); return
    top = p[0]; moved = False
    for w in ((top + 1) % n, (top - 1) % n):
        q = p.index(w)
        if q <= te or adj(p[q - 1], p[q], n): continue
        ws = not (q + 1 < n and adj(p[q], p[q + 1], n))
        g = 1 if (te == 0 and ws) else (7 if (te == 0 or ws) else 13)
        moved = True
        chains(p[:q][::-1] + p[q:], n, acc + g, path + [(top, w, g)], out)
    if not moved: out.append((acc, path, list(p), 'stuck'))
p = [int(x) for x in sys.argv[1:]]; n = len(p); out = []
chains(p, n, 0, [], out)
out.sort(key=lambda t: -t[0])
print(len(out), "maximal chains; best", out[0][0])
for acc, path, st, why in out[:12]:
    print(acc, why, ' '.join(f"{a}->{b}(+{g})" for a, b, g in path), '| end', st)
