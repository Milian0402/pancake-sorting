# Early 13/8 checks at commit 801e1e8

The [review](pancake-review.md) and original logs apply to [this early snapshot](../../archive/13-8-initial/README.md). It used ⌊(13n + 15)/8⌋. The merged #79 supersedes those claims. The [pinned sorter and data](../base/README.md) suffice for the following commands, run from `experiments/review79/` with Python 3.11 or later and assertions enabled.

~~~sh
python3 ../base/check_pancake.py ../base/certificates/standalone_13_8_certificate.json
python3 concrete.py
python3 concrete.py --generate
python3 exhaustive.py
~~~

The second command replays 3,379 targeted stacks from `witnesses.json`. The third regenerates stacks from paths and orientation choices. Both identify the actual leaf by the cut list passed to the sorter. The stacks have been reindexed by matching the same certificate leaves to the sorted, zero-based traversal in `../base/check_pancake.py`. The original logs use the earlier traversal order. The helper `ties.py` tracks orientation constraints imposed by choosing the predecessor first. The exhaustive test reproduces the n = 9 and n = 10 runs. See `replay.log`, `exh.log` and the historical `full.log`.

## Historical verifier test

The old auditor used Python assertions. The [mutation log](mutation.log) records the difference with optimization enabled. To reproduce it, set `REVIEW` to the absolute path of this directory and run the two commands below from the root of a checkout of **801e1e8**. They modify only a temporary copy. The current auditor has its own negative tests in the root suite.

~~~sh
python3 "$REVIEW/mutation.py"
python3 -O "$REVIEW/mutation.py"
~~~
