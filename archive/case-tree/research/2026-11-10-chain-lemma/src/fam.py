"""Direct sum: k shifted copies of a gadget (values 1..s, top first). Prints values 0..sk-1."""
import sys
g = [int(x) for x in sys.argv[1].split()]; k = int(sys.argv[2]); s = len(g)
print(' '.join(str(j * s + v - 1) for j in range(k) for v in g))
