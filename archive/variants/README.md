[Archive](../README.md) · [Research history](../../HISTORY.md)

# Side investigations

These files preserve earlier lines of reasoning that did not all enter the main research snapshot. Some disagree with one another. Each note describes its own assumptions. No proof in the final bound depends on this directory.

| Investigation | Evidence and limitations |
|:---|:---|
| Endpoints | [Potential functions](ENDPOINT_POTENTIALS.md) and [forgetting endpoint labels](ENDPOINT_ANONYMIZATION.md) tested what information determines a move. |
| Compound moves | [Five-flip audit](notebook/p2-five-flip-audit-rerun.md), [frequency estimates](notebook/ready-p2-family-and-density-theorem.md) and [remaining conditions](notebook/post-p2-harvest-status.md) describe successive attempts to pay for difficult episodes. |
| Adversarial structures | The [hard-chain classification](ISSUE20_HARD_CHAIN.md) and [LIFO cells](notebook/issue20-amano-lifo-cell.md) concern restricted families. |
| Repeated configurations | The [stateful controller](STATEFUL_9_9I_CONTROLLER.md) and [two-return calculation](notebook/persistent-9-9i-two-return-batch-theorem.md) analyze a particular recurrence. The [audit](NEAR_RECORD_AUDIT.md) lists the additional conditions for a general bound. |
| Withdrawn construction | The [comb certificate](data/comb_closure_certificates.json) and its [checker](src/verify_comb_closure.py) belonged to a September 2 approach that was reverted. They are retained for comparison. |

## A shortcut that failed on 30 August

Could nine replacement patterns handle the 2009 cases that came out over
budget under the proposed weights? The [first test](src/compile_p2_family_coverage.py)
matched only 9 of 302 ordinary cases. The [second](src/compile_compound_p2_factorization.py)
tried to split each of six longer cases into two groups of six flips. None
had the required split. These results rule out the proposed matching rules.
They leave other possible rules open.

To reproduce the counts after [setup](../case-tree/PUBLISHED_18_11.md#setup),
run `python3 archive/variants/check_2009_attempts.py` from the repository root.
The original [coverage](tests/test_p2_family_coverage.py) and
[factorization](tests/test_compound_p2_factorization.py) tests still assert
the unsuccessful hypotheses and are expected to fail. The final proof
uses its own certificates.

## Running the archived work

The [Lean files](proof) prove local statements about contractions, projections and simulation. Two early drafts needed repairs to their proof steps for the pinned Lean release. The theorem statements are unchanged. In particular, `potential_trace_identity` in [LongBlockContraction](proof/LongBlockContraction.lean) compares an abstract expression with itself. It gives no independent proof about the weight of an arbitrary physical stack.

Run `python3 scripts/check_archive_lean.py` from the repository root to check these four modules and the eleven in [the main archive](../case-tree/proof). The [endpoint experiment](ENDPOINT_ANONYMIZATION.md#commands) has its own [support modules](endpoint) and uses the reconstructed 2009 inputs. The other [source files](src), [tests](tests) and [data](data) are historical fragments from several revisions. They preserve the original relative paths and may require supporting files from those revisions. They do not form a single build.
