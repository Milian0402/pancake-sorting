# Pancake sorting in 21/13 n + O(1) prefix reversals

Read [the argument](argument.md) first. The signed finishing lemma is in its appendix. This is a proposed computer-assisted proof, with finite checks and a Python implementation. Independent review remains open.

## Use

Run with standard Python 3.11 or later, with assertions enabled. Tests here used Python 3.14.10. No compilation or external services are required. Input labels are a permutation of zero through n−1. A returned integer k means reverse the first k entries.

~~~sh
python3 sort21.py 0 3 1 6 4 5 7 8 2
python3 demonstration.py
~~~

For a batch, import from `sort21` to reuse tables.

- `core(p)` uses the new replacement plans and the PR's small terminal rules. Its bound is ⌊(21n + 24)/13⌋. This path does not load the signed tables.
- `certified(p)` uses the handoff and achieves the proposed ⌊(21n − 6)/13⌋ bound for n ≥ 2. Loading the finishing tables can require several hundred MB.
- `sort(p)` additionally replays the output and compares against the shortened answer from the pinned PR, retaining the shorter valid answer. This is the command line default. The PR comparison can cost extra computation.

## Reproduce the checks

Run each command as a separate process from this directory. The supplied logs are examples. Dictionary order can differ between executions.

| Command | Scope | Log |
|---|---|---|
| `python3 verify21.py` | Original roots, symbolic coverage, weights, overlap proof, small inputs and handoff margins | `check21.txt` |
| `python3 verify.py` | Earlier signed finishing lemma, including the inverse enumeration and 600,739 signed plans | `finish-check.txt` |
| `python3 crosscheck.py` | Recompute all overlap sets by a separate slot assignment algorithm | `crosscheck.txt` |
| `python3 replay21.py` | Instantiate and replay all nonexcluded word occurrences using physical lengths | `replay21.txt` |
| `python3 test21.py` | Previously open examples, all targeted joint states and a seeded sample | `test21.txt` |
| `python3 test_core.py 9` | Exhaustive core and signed prefix replay through n = 9 | `exhaustive.txt` |
| `python3 negative.py` | Reject five intentionally corrupted in-memory plans | `negative.txt` |
| `python3 demonstration.py` | Reproduce the selected 67-pancake comparison | `example.txt` |
| `python3 frontier.py` | Check the separate, incomplete 8/5 search | `frontier.txt` |

The primary checks are the first two. The others supplement them. The overlap programs share state definitions and the same underlying plans. Their agreement tests the enumeration logic. A finite verifier cannot certify its own implementation or prove the reduction from arbitrary stacks.

To regenerate the earlier [signed plans](signed.md) in memory, use a C++20 compiler and run from this directory. The shared library filename is fixed by `signedsolver.py`. The stored tables stay unchanged.

~~~sh
c++ -O3 -std=c++20 -shared -fPIC signed.cpp -o signed.dylib
python3 regenerate.py
~~~

## Certificate format and provenance

The files under `pinned/` and `certificates/` are unchanged from [the pinned PR commit](../../archive/13-8-initial/README.md). The later [PR revision](../../archive/13-8-revised/README.md) has different numbering and finishing logic. The data in this package should be read with the included base. The signed finish uses `small.json.gz`, `exact.json.gz`, `finish.py` and `landings.py`. The earlier finite root checker is `check_pancake.py`.

`repairs.json.gz` is a JSON array with three maps. The first is keyed by zero-based ordinary leaf index in the sorted traversal of `check_pancake.py`. The next two use JSON strings of canonical states. A state consists of a physical token list, edge list and cycle flag. Tokens [x,x] and [x,y] name a singleton and block respectively. A null token is a gap. A plan is an array of symbolic cut lengths, an observation with a full map of children, a three-way gap peek, a forced impossibility, or a null value at one of the checked deferrals. Null plans are forbidden at the final level. The verifier regenerates the needed keys. A separate deterministic ordering check compares the executable's leaf numbering with the checker's traversal.

The search used bounded searches over prefix cuts, restarts, beam search and additional endpoint and gap observations. The package supplies the plans, their full finite checks and the sorter. The exploratory search programs and their compiled libraries are unnecessary for replay and are omitted. The inputs to `test21.py` include the former 48 open examples in `examples.json`.

`next8.json.gz` is a separate map over states of the current certificate that fail the 8/5 weights. Non-null values hold successful alternative plans. Null values identify the 3,218 open at this stage. The [follow-up](../search85/README.md) repairs another 658. To resume, load the JSON with `gzip.open` and use `verify21.state(key)` to decode each key. The 21/13 sorter never consults this map.
