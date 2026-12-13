"""Find a small example that actually invokes the replacement engine."""

from sort21 import engine, certified, apply
from finish import certified as earlier, sorter
from test21 import stack, rng


def main():
    eng = engine()
    rng.seed(72)
    best = None
    for i, k in enumerate(eng.third):
        if i >= 240:
            break
        p = stack(k)
        if p is None:
            continue
        start = eng.hits["joint"]
        seq = certified(p)
        if start == eng.hits["joint"]:
            continue
        signed = earlier(p)
        old = sorter.sort(p)
        assert all(apply(p, m) == list(range(len(p))) for m in [seq, old, signed])
        delta = min(len(signed), len(old)) - len(seq)
        if not best or delta > best[0]:
            best = (delta, i, p, old, signed, seq)
    d, i, p, old, signed, seq = best
    print(
        "Size",
        len(p),
        "PR",
        len(old),
        "earlier signed",
        len(signed),
        "new",
        len(seq),
        "saved vs better",
        d,
    )
    print("Input", *p)
    print("Flips", *seq)


if __name__ == "__main__":
    main()
