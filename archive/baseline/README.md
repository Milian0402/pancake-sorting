[Archive](../README.md) · [Benchmark methods](../../proof85/benchmarks/classical/README.md) · [Measurements](../../docs/BENCHMARKS.md)

# Before Quick and the faster Lean checker

The first version below 8/5 already proved the flip guarantee. This directory preserves the earlier code needed to measure what changed next. It is the reference labeled **82** in the timing files.

## Native comparison

The [15 C++ files](solver) are the inputs used by the earlier native solver. The [build helper](../../proof85/benchmarks/classical/prepare_refs.py) checks their file names and SHA-256 digests, then compiles the older and newer implementations separately. It also checks the [external case file](../case-tree/PUBLISHED_18_11.md#setup) and supplementary rules. From the repository root, run

```sh
make fetch-2009
cd proof85/benchmarks/classical
sh run.sh build
sh run.sh equivalence
```

The comparison checks the policies that should still give identical flip lists. Quick and Array are separate choices.

## Earlier Lean selector

The three [Lean entry files](lean) use the original list-based checker. The supporting proof modules are shared with the present version. [FastReplay](../../proof85/lean/Direct/FastReplay.lean) proves that the new checker always returns the same answer.

To build both executables in separate directories, start in a clean clone at the repository root. This requires two full Lean builds. The temporary directory holds the old version and its build products.

```sh
previous="$(mktemp -d)"
git archive HEAD proof85 | tar -xf - -C "$previous"
cp archive/baseline/lean/*.lean "$previous/proof85/lean/"
make -C "$previous/proof85" verify-lean
make -C proof85 verify-lean

make fetch-2009
cd proof85/benchmarks/classical
sh run.sh build
sh run.sh python
python3 lean_cost.py "$previous/proof85/lean/.lake/build/bin/certified" \
  ../../lean/.lake/build/bin/certified .build/lean
```

To inspect the stored comparison without building either version, see the [selector and pipeline times](../../data/certification.csv) and [sampling details](../../proof85/benchmarks/classical/results/README.md#lean-certification).
