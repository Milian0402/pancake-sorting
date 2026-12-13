[Overview](../README.md) · [Short history](../HISTORY.md) · [Current proof](../PROOF.md) · [Verification guide](../docs/VERIFY.md)

# Earlier attempts

These are research snapshots from August through December 2026. A claim marked “current” or “open” inside an old note refers to that stage of the work. The [final proof](../proof85/README.md) has its own certificates and runs independently of the earlier proposals.

To replay the 2009 case tree or run its historical tests, start with the [external input setup](case-tree/PUBLISHED_18_11.md#setup). The archived inputs rebuilt by that step stay local.

Some older notes use pull request numbers from the original research history. The [13/8 argument](../docs/13-8.md), [21/13 proof](../proof21/README.md) and [first solver below 8/5](baseline/README.md) correspond to 79, 80 and 82. The archived tables and command-line options keep their original identifiers.

Two programs have small maintenance fixes. The [matching search](case-tree/research/2026-11-10/src/pairup.c) now records each newly reached matching once across workers. The [energy game](case-tree/src/hunter_engine_game.py) accounts for the different memory units reported by Linux and macOS. The original measurements are unchanged.

## Browse by question

| Question | What the attempt showed | Record |
|:---|:---|:---|
| Can the 2009 case table be replayed? | 2,296 records, with 558 spending their entire allowance. | [Archived cases](case-tree/PUBLISHED_18_11.md) · [Accounting](case-tree/data/champion_analysis.md) |
| Could a new price for the same moves suffice? | Several proposed prices failed on explicit families. | [Potential frontier](case-tree/POTENTIAL_FRONTIER.md) · [Endpoint experiments](variants/ENDPOINT_POTENTIALS.md) |
| How little of the stack does a strategy need to see? | Looking up neighbors on demand recovered a 5/3 bound. | [Reveal game](case-tree/GAME_PROOF.md) |
| What prevented 1799/1100? | Local replacements left an unresolved cost when a difficult configuration returned. | [Proof attempt](case-tree/RECORD_1799_1100_PROOF.md) · [Audit](case-tree/AUDIT_1799_1100_SEMANTICS.md) |
| Can a 3/2 strategy use only prefixes? | Some runs admit cheaper batches. A change of model invalidated part of the original evidence. | [Correction](case-tree/notebook/hunter-potential-correction.md) · [Batching experiments](case-tree/notebook/three-halves-attack.md) |
| When does a shortcut fail? | One proposed accounting rule fails at 14 pancakes. | [Counterexample](case-tree/notebook/issue20-state-potential-refutation.md) |
| What if a segment is already in order? | The other pancakes can be inserted in at most two flips each. | [Construction](case-tree/notebook/monotone-seed-sort.md) · [Other identities](case-tree/research/2026-09-13/README.md) |
| Can changing pairs avoid expensive moves? | It helped on specific inputs. The general cost remained open. | [Run-game ledger](case-tree/notebook/research-ledger.md) · [Pairings](case-tree/notebook/two-pairings.md) |
| Are the examples actually hard? | Some 40-pancake stacks require 44 flips. | [November searches](case-tree/research/2026-11-10/README.md) · [Chain lemma](case-tree/research/2026-11-10-chain-lemma/README.md) · [Shortest words](../data/patterns.csv) |

For a fuller account, the [working log](case-tree/SWINGS.md) records false starts and corrections. The [case-tree snapshot](case-tree/README.md) contains the main August–November notebooks, software and tests. The [variants](variants/README.md) preserve additional material from side investigations, including a withdrawn construction.

## How the December proofs fit together

| Stage | What changed | Where to look |
|:---|:---|:---|
| Initial 13/8 | A finite certificate and Lean arithmetic with additive numerator 15. | [Original version](13-8-initial/README.md) · [Review](../experiments/review79/pancake-review.md) |
| Revised 13/8 | Sharper finishing rules lowered the numerator to 6. | [Revised version](13-8-revised/README.md) |
| Complete 13/8 | A proof over concrete permutations in Lean, including 494 finishing patterns. | [Mathematics](../docs/13-8.md) · [Theorem](../proof/PancakeProof/Main.lean) |
| 21/13 | Simulated moves guide the actual choices. One certificate check uses the native evaluator. | [Proof](../proof21/README.md) · [Experiments](../experiments/README.md) |
| 71/44 and 8/5 | Incomplete searches recorded both repairs and obstructions. | [Smaller coefficients](../experiments/README.md#open-coefficient-searches) · [Original 8/5 search](../experiments/search85/README.md) |
| Below 8/5 | Changing the price of a group repaired the old cases. A new complete traversal and repeated savings established the theorem. | [Replay](../proof85/history/README.md) · [Technical proof](../proof85/PROOF.md) |
| Faster implementation | Quick, Array and a new Lean checker targeted different costs. | [Earlier implementation](baseline/README.md) · [Comparisons](../docs/BENCHMARKS.md) |

Older tables and scripts use short revision labels. **79** denotes the 13/8 line of work, **80** the 21/13 experiments and **82** the first implementation below 8/5. **83** added the faster implementations. Some reviews also identify a particular revision by a short hash. The links here point to the corresponding material in this collection.
