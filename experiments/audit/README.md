# Pancake self-review · 11 December 2026

Start with [the assessment](review.md) of the [earlier proposal](../base/README.md). [The opening extension](opening.md) is a conditional argument.

## Reproduce

Run from `experiments/audit/` with Python 3.11 or later and assertions enabled. Python 3.14.10 was used here. The Python scripts need only the standard library. The signed tables and exact paths can consume several hundred MB when loaded. Run each command as a separate process.

~~~sh
python3 alternative.py
python3 signed_audit.py
python3 compare.py 9
python3 compare.py
python3 witness.py
python3 timings.py
python3 opening.py
python3 best_test.py
python3 best_flips.py 0 2 4 3 6 7 8 1 5
~~~

The last command prints prefix lengths. Inputs are unique integers from 0 to n−1. For batches, import the best function from best_flips. It uses exact search through size nine and chooses among multiple strategies at larger sizes.

The optional exhaustive opening check requires a C++17 compiler.

~~~sh
c++ -O3 -std=c++17 open_all.cpp -o open_all
./open_all 13
~~~

## What is separate from the original proof?

- alternative.py reconstructs the nontrivial initial cases from the input side of the probe, checks the plans, and follows both failed choices on the same symbolic input. For efficiency it records all decision nodes visited by unresolved trials before introducing any information from a second choice of H. In a second trial it can ignore a branch absent from all these traces, because removing the additional information would still allow the same physical failure. Each projection keeps the knowledge of the local decision tree distinct from observations made on the physical input. The output log counts labeled paths before deduplication, so the count of singleton paths exceeds the number of distinct states.
- signed_audit.py uses the new interpreter's primitive operations. It reconstructs the small cases and large exceptions, testing all numerical rotations of the relevant expanded target cycles. Neither new proof checker imports the reviewed sorter or its verification code.
- compare.py imports the two actual public functions. Its exact search starts from the identity and does not consult the reviewed finishing tables. The command with argument 9 performs this exhaustive comparison. The no-argument command runs the selected demonstration and the random and structured tests.
- The [logs](logs/) record the comparisons, independent checks and opening tests. The [earlier package](../base/README.md) has its own instructions and logs.

## Inputs

The [earlier proposal](../base/) uses data from [commit 801e1e8](../../archive/13-8-initial/README.md). The comparison imports the [merged sorter](../../src/pancake_13_8_sorter.py) with its [two certificates](../../certificates/). These files match the [eaefb8d revision](../../archive/13-8-revised/README.md) used in the original comparison.
