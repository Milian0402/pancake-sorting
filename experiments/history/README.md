# Shorter pancake sorting

See [the argument](argument.md) for the conditional bound, tests, and the early 21/13 search. This folder contains a Python experiment based on [PR #79 at 801e1e8](../../archive/13-8-initial/README.md). The files under `../base/pinned/` and `../base/certificates/` are unchanged inputs from that commit. The logic for the new finishing step is in shorter.py. Run with standard Python 3.11 or later and assertions enabled. Tested on Python 3.14.10.

```sh
python3 shorter.py 0 3 7 5 2 6 8 4 1
python3 rebuild.py
python3 verify.py 9
```

The first command compares the original and modified flip sequences. The second regenerates the signed finishing words in memory and checks them against finish.json. The third verifies both finite certificates, runs the concrete finish tests, compares both sorters through size 9 and runs 600 additional checks. Use 8 in place of 9 for a quicker test. The numeric rows of results.txt give size, inputs tested, old maximum, new maximum and number of strictly improved inputs.

The optional research files partial_21_13.json and open.json are indexed by the zero-based leaf traversal of `../base/check_pancake.py`. The traversal sorts observation keys for reproducibility. Each partial solution is a list of cuts or a decision tree indexed by canonical child states. Each remaining problem includes the input tokens, known edges, cycle flag and the original cuts. These files are checked by verify.py and are not used by shorter.py.
