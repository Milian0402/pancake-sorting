# The 3,218 earlier cases

The [earlier list](../../experiments/search85/original-3218.csv) contains **3,218 distinct symbolic states** and **3,292 associated words**. Several states occur with more than one word. Earlier experiments found alternative plans for some states and proved obstructions to a particular search for others. Those labels are preserved in [closure.csv](closure.csv).

The original experiment charged 8 for a singleton, 11 for a bar and 5 for a flip. Write $x$ and $y$ for the decreases in the two piece counts. Every recorded word of length $k$ was short of its price by one point,

$$
8x+11y-5k=-1.
$$

Under the weights used in this proof the margin is $8x+10y-5k=-1-y$. All the words in this list create at least one net bar, so $y\le-1$. The table shows the result of replaying every original word and taking the smallest margin in each state.

| New margin | Words | States by minimum margin |
|---:|---:|---:|
| 0 | 985 | 952 |
| 1 | 2,305 | 2,264 |
| 2 | 2 | 2 |
| **Total** | **3,292** | **3,218** |

All 318 former obstructions are included. No negative margin remains in this list. The old impossibility claims refer to the earlier weights and allowed extensions. They can remain valid. Lowering a bar's price helps moves that create bars, and can hurt moves that consume bars. Consequently the historical replay alone does **not** justify the general theorem. The new ordinary traversal checks its own complete set of branches and endgames independently.

## Verification

Run the following from `proof85/`.

```sh
python3 history/history.py
python3 history/legacy.py lean
cd lean
lake build Direct.History
```

* [history.jsonl](history.jsonl) stores the original index, status, obstruction category, alternate status, symbolic state and all words in that order. A state gives the visible endpoints, known contacts and closure flag. A gap is `null`. A cut counts current symbolic pieces.
* [history.py](history.py) expands the words into cuts and zero-cost joins, compares both prices and checks a total of 9,876 concrete realizations. It rejects duplicate or missing indices. Run it with `--write` to regenerate the CSV.
* [legacy.py](legacy.py) emits 46 small Lean batches. [Review.lean](Review.lean) checks both inequalities and proves that a symbolic word can be used on physical inputs realizing the stated view and contacts. `Pancakes.History.size` counts the emitted records, `approved` checks all of them and `progress` proves the corresponding physical implication.
* The provenance and identity of the list are checked outside Lean. To compare it with the original 21/13 inputs bundled here, run `python3 history/extract.py ..` from `proof85/`. The original CSV's SHA-256 is `79cd9a3621816cedff4c3215b257612a6fcd67de5a376ec2bdb0a320d0ddaf6e`. The complete proof is independent of the earlier solver.

## The two examples in the 13/8 argument

The [two examples](../../docs/13-8.md#6-exact-optimality-of-138-for-the-current-move-set-and-two-weight-potential) from the 13/8 proof are a separate question. They restrict what the old per-episode analysis can prove. For each one, the table below compares **complete** sorting words. The old episode lengths of seven and six in the earlier calculation cover only the first part of the sort.

| Initial stack | Old solver | New shortest word |
|---|---:|---|
| `2 3 9 11 10 0 1 7 5 6 12 8 13 14 4` | 15 | **11** flips, `3 11 12 8 4 11 2 14 15 6 10` |
| `9 10 4 11 2 5 6 1 3 7 8 0 12` | 15 | **10** flips, `2 3 8 11 4 8 10 4 9 12` |

[Barriers.lean](../lean/Direct/Barriers.lean) verifies both old words, both new words, and the impossibility of a shorter solution in each case. The new words remain shortest after appending any number of larger pancakes in sorted order. The proof of these examples can be checked separately with `lake build Direct.Barriers` from `proof85/lean/`.
