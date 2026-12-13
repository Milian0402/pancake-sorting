# Pancake sorting · the 8/5 search

12 December 2026 · Unsigned permutations · Prefix reversal counts

**Result.** The 8/5 bound remains open. This package contains verified progress on two different finite problems and a proposed obstruction to one of the proof methods. The proposed 21/13 guarantee is unchanged. No claim of optimality or priority follows.

| Experiment | Inputs requiring repair | Newly verified | Still open |
|---|---:|---:|---:|
| Original 8S + 11B with cost 5 per flip, last open set | 3,218 | 658 | 2,560 |
| Restart with 16S + 21B and cost 10 per flip, original PR leaves | 1,313 | 1,253 | 60 |

The rows use different partitions of inputs. Their successes cannot be added. In the first row the running total is 9,119 of 11,679 distinct deficits. Every one of the 311 original open keys with 13 through 17 known links now has a replacement. Here a key represents a family of stacks. These are counts of verified plans, with no weighting by the frequency of a stack.

## The reason to change the weight

S counts singleton runs and B counts longer runs, using cyclic adjacency. The original 8/5 potential pays exactly 5 points when two singletons merge. A flip costs 5, so a sequence of those joins cannot eliminate an existing deficit. A word decreasing S by seven and increasing B by two in seven flips releases 34 against a cost of 35.

The accompanying [obstruction argument](obstruction.md) explains why increasing the search depth alone cannot finish the original table. For 318 particular views, the two types of observations in this certificate always have an answer retaining the obstruction. For the first input, arbitrarily long episodes are necessary on some realizations, even with full information, if the original runs must stay intact. The concrete stack in stack.txt has minimum paying length ten. The ten flips complete one episode. Sorting the stack takes further flips.

The alternative keeps the singleton coefficient 16/10 = 8/5 and lowers the block coefficient to 21/10. Each direct singleton pair now earns one point above its cost, and the seven-flip word releases 70 against a cost of 70. All 318 tree obstructions are covered this way. As a cross-check on the same 3,218 inputs, the new weights alone admit 2,266 of the old words, and 95 further keys have replacement plans. That leaves 857 on this restricted comparison. It ignores newly deficient words elsewhere and is insufficient for a bound.

The second row therefore starts again from all 3,453 ordinary leaves in the pinned PR. Of those, 2,140 already meet the new budget. The remaining 60 deficits after replacements are listed in alternative-open.csv. Among them, 55 eliminate five singletons and create one block in six flips, and 5 eliminate three singletons and one block in seven flips. Both types fall one point short. The alternative can use the existing direct rules outside the ordinary leaves. A single join releases at least 11, a block-block join in two flips releases 21, and the four-flip probe joining one singleton and two blocks releases 37. An extra join brings that to at least 48. A favorable fifth join involving a block brings it to at least 53. Terminal handling and full coverage still have to be justified before a global result.

## Verification

The source is the [801e1e8 version of PR 79](../../archive/13-8-initial/README.md). All leaf numbers use the zero-based sorted traversal in the enclosed checker. The shared [base directory](../base/) provides the pinned sorter, certificate and the earlier 21/13 data. The earlier overlap proof and finishing tables are separate from this experiment.

Run these commands from this directory with Python 3.11 or later and assertions enabled. No external packages or compilation are needed for verification.

~~~sh
python3 check.py --physical
python3 exact10.py
~~~

The first command rebuilds the baseline, verifies the old 8,461 repairs, then checks the new plans from the full branches of their decision trees. Every recorded word is replayed by reversing prefixes of named endpoints and splitting again at missing bonds. The checker requires a strict run decrease and enough potential drop. It regenerates every answer to a requested endpoint observation or gap peek. The additional physical test constructs a concrete stack for each new word and replays literal flips. A successful concrete example tests the implementation. The symbolic coverage argument must still hold for all realizations.

The second command checks the explicit 10,002-pancake instance, including its graph girth, the ten-flip witness and the finite exclusions in the proof. See check.txt and exact10.txt for the logs. The mathematical arguments still need independent scrutiny.

## Files and continuation

* original-3218.csv holds the full input key, both outcomes and the obstruction classification. The index is the ordering of the null keys in base/next8.json.gz after sorting the JSON key strings.
* alternative-open.csv holds the unresolved original PR leaf numbers and their exact symbolic keys for the restart.
* plans.json.gz holds three maps. The hunt map uses the original open index with weights (8,11,5). The transfers map uses that same index with weights (16,21,10). The half8 map uses original PR leaf numbers with weights (16,21,10). Only verified replacements are present.
* Each key lists the tokens, mandatory cyclic bonds and a closed-cycle flag. A pair of equal names is a singleton, an unequal pair is an oriented block, and null marks a possibly empty gap. A word contains prefix lengths in the changing symbolic list. Other plan nodes are endpoint queries, three-way gap peeks or forced physical adjacencies that contradict maximality.
* The optional search directory contains a bounded search for individual keys using C++17 and Python. It combines searches over direct joins and setup flips with a beam of promising words. When a word cannot be found, it considers several observations and follows the branch that appears to need the least additional work. This is a continuation tool. The original discovery runs also used restarts, reused earlier plans and varied the search limits. A failed search is inconclusive.

To exercise the search on a repaired restart leaf, use the commands below on a machine with a C++17 compiler and a POSIX shell. The build writes only under search/compiled. Change the index to one in alternative-open.csv to continue. Use original or transfer instead of restart to address the other two maps. An optional --save option writes a new verified JSON candidate. No command changes the supplied plans.

~~~sh
sh search/build.sh
python3 search/search.py restart 69 --nodes 400
~~~

A promising next step is to treat the remaining original PR leaves together. Where two singleton neighbors are selectable, only inputs for which both choices fail need another repair. This can cut down the cases, but all compatible ways of combining the observations must be checked.
