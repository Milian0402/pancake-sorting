# Burnt pancake sorting

[Read both proofs (PDF)](proofs.pdf) · [Lean sources](lean/Burnt.lean)

A flip reverses a nonempty prefix and changes every sign in it. The target is $(+1,\ldots,+n)$.

**[Diameter](BURNT.md).** The largest distance between two signed stacks satisfies

$$
B_n=\frac{3n}{2}+O\left(n\left(\frac{\log\log\log n}{\log\log n}\right)^{1/3}\right).
$$

The [Lean theorem](lean/rate/SharpDiameter.lean#L45-L60) fixes the leading constant. The exact formula for $B_n$ remains open. The upper bound uses [scheduling](SCHEDULE.md) and [batching](BATCHING.md).

**[Mean distance](MEAN.md).** For a uniform choice among all $2^n n!$ signed stacks, let $D_n$ count the fewest flips to the target. [Lean proves](lean/mean/MeanSharp.lean#L33-L40) that

$$
\mathbb E D_n=n+(1+o(1))\frac{n}{\log_2 n}.
$$

**Concurrent work.** [Yunpeng Li](https://hexagonmath.org/2612.10214v1) obtained the same asymptotic constants with stronger quantitative error bounds. This repository provides self-contained Lean 4 proofs of both asymptotic results.

## Verify

From the repository root with Python 3.11+ and [Lean 4.30.0-rc2](lean-toolchain), run

```sh
python3 burnt/verify.py
```

The [verifier](verify.py) builds from source, treats warnings as errors, [checks axiom dependencies](Audit.lean) and replays both proofs with `leanchecker --fresh`. Only Lean and its standard library are required for the proofs.

The arguments draw on [Cibulka’s potential](https://arxiv.org/abs/0901.3119), [signed constructions](https://arxiv.org/abs/1601.06278), [Qin, Sun and Wang’s batching argument](https://arxiv.org/abs/2612.29200v1) and the ordered pattern bounds of Klazar and Marcus.
