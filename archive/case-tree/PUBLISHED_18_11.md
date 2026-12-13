# Published `18/11` leaf evidence

The 2009 paper by Chitturi et al. points readers to the authors’ UT Dallas
site for the full flip sequences. This project links to the archived text file.
Our verifier replays it without the original Java generator. The current Lean
proof, current solver and saved timing summaries all work without this file.

## Setup

Use Python 3.11+ on Linux or macOS. Run from the repository root. The first
command makes an HTTPS request to the Internet Archive only if the local
source is missing. The second checks the restored inputs and replays the
leaf macros offline.

```sh
make fetch-2009
make verify-2009
```

If the archive is unavailable, you can import a previously saved copy of
the original text or a gzip of that text. Use bytes saved directly from the
[raw snapshot](https://web.archive.org/web/20130311045101id_/http://www.utdallas.edu:80/~hal/PancakeSolution/pm/Completed%20Solution%209-5-07.txt).
Opening and saving the text in an editor can change its line endings.

```sh
python3 scripts/cases_2009.py --file "/path/to/Completed Solution 9-5-07.txt"
make verify-2009
```

The [importer](../../scripts/cases_2009.py) checks the source size and SHA-256
before reading any cases. It rebuilds thirteen historical files and compares
their exact bytes with [SHA-256 digests](../../scripts/2009.sha256) from the
original experiments. A mismatched input stops the import. Move a conflicting
local file aside before retrying. Running the setup again reuses a verified
local copy and restores missing tables. The local files are ignored by Git.

Five search batches recover their starting positions from the IDs in the
wave logs. Six seed and root tables use the original reveal-game and record
translators, two lists of selected case IDs and the campaign’s initial pool.
Two research records pair our measurements with the corresponding starting
positions using the case IDs in their `.in` templates.
The [two unsuccessful shortcut tests](../variants/README.md#a-shortcut-that-failed-on-30-august)
also use that input. The present solver and proof use their own certificates.
If neither the snapshot nor a saved copy is available, a new installation
cannot run the historical replay or rebuild the classical comparison.

## Pinned source

- Original filename: `Completed Solution 9-5-07.txt`
- [Archived authors' file](https://web.archive.org/web/20130311045101id_/http://www.utdallas.edu:80/~hal/PancakeSolution/pm/Completed%20Solution%209-5-07.txt)
- [Archived applet page](https://web.archive.org/web/20080513233007id_/http://www.utdallas.edu/~hal/PancakeSolution/pm/index.html)
- [Archived applet readme](https://web.archive.org/web/20080706173904id_/http://www.utdallas.edu/~hal/PancakeSolution/pm/readme.txt)
- Uncompressed SHA-256: `2803b31bab51d5748047374bd5944cf6848d9b0f3246da1add2385573c81b982`
- Uncompressed size: 684,247 bytes and 25,099 lines
- Local path after setup: `archive/case-tree/data/published_18_11_certificate.txt.gz`

The verifier hashes the uncompressed bytes. Equivalent gzip containers work.
The source is external to this distribution and outside its Apache license.
See the [attribution](../../NOTICE).

The applet page names a `Pancake.zip` Java-source download, but no capture of
that zip has been recovered. The archived `PancakeGUI.class` is only the UI and
references missing engine classes, so it cannot independently regenerate the
case split.

## What is checked

`src/verify_published_certificate.py` checks all 2,296 listed leaf macros and
15,915 transitions. It independently verifies:

1. the text grammar and complete-file identity;
2. each character-level prefix reversal;
3. each declared local contraction;
4. the singleton and block count changes; and
5. every scaled `18/11` potential inequality.

The replay finds a maximum macro length of 12 flips, 558 zero-slack cases, and
1,738 strict-surplus cases.

## Separate coverage check

The leaf replay above is not by itself a standalone reconstruction of the
published theorem. The archived file contains successful leaves, but does not
explicitly encode enough ancestry to prove that they exhaust every arbitrary
permutation. Accordingly, `verify_published_certificate.py` deliberately
reports `case_tree_coverage_verified: false`: that program verifies leaf
arithmetic only.

The separate fail-closed pipeline documented in [AUDIT.md](AUDIT.md)
reconstructs that ancestry and checks it forward. It consumes all 4,386
single-letter obligations. Its bounded all-role audit checks 614 coordinates
and 633 realizations, with none unresolved inside the observed marginals. The
parent-derived marginal census then leaves 294 candidate cells across 19 nodes.
That earlier count came from a matcher that failed to backtrack after an
adjacency-invalid first embedding. With that corrected, all 2,709 omitted
parent-derived cells discharge. A conservative follow-up removes the inferred
support and positional-alias assumptions by treating every concrete alias as
distinct and allowing all known-role subsets to coexist within an unchanged
parent frame; all 2,670 resulting coordinates discharge. A new constructed
observation audit validates 171 endpoint-role templates at 128 nodes using an
independent cell, support and bond enumeration. This closes the coverage
quantifier without claiming to recover the missing historical generator.
A separate cut audit lifts all 15,915 archived reversals to concrete maximal-run
boundaries and isolates 4,698 spectator-sensitive junctions. Empty-gap,
nonmerge and accidental-merge outcomes expand into 67,136 exact branches.
Near-record accounting leaves 15,307 carried
merges across 3,701 transitions. Single-bond suffix replay closes 14,231 and
isolates 1,076 later-cut split branches. A separate bond-erasure coupling
closes all 1,076 plus arbitrary nested accidental merges at the physical-action
and score level. Coverage-route actions and universal root successors now
execute. Finer attachment modes and recurrence remain separate open gates.

The published paper is [An 18/11 upper bound for sorting by prefix reversals](https://www.sciencedirect.com/science/article/pii/S0304397508003575).
The first author's [dissertation](https://www.researchgate.net/profile/Bhadrachalam-Chitturi/publication/308524758_ON_TRANSFORMING_SEQUENCES/links/57e64be408aed7fe4667bb11/ON-TRANSFORMING-SEQUENCES.pdf)
also describes the case generator's breadth-expansion method and the roles of
the flipper and verifier, but does not include the Java source.

## Machine-readable structural bundle

`src/compile_published_controller.py` combines the pinned leaf evidence and the
reconstructed explicit ancestry into one fail-closed structural bundle. It
preserves the nine root cases, all 131 refinement nodes, 2,295 physical macro
leaves, and the unique typed induction leaf. It does not flatten the leaves
into freely selectable actions.

The historical proof also uses surplus-successor and grid-discharge outcomes
that are not explicit archived leaf edges. The generated bundle records them as
external coverage obligations. The constructed multi-letter coverage schema is
complete. The downstream attachment bundle now resolves the 4,386 ordinary
routes and 11 joint-class cells into 4,397 typed zero-flip edges with exact
targets and letter maps. The base structural bundle still records them as
external obligations, so it does
not claim to be a complete action DAG.

After setup, run the following from `archive/case-tree` for a summary or the full structural bundle.

```sh
python src/compile_published_controller.py

python src/compile_published_controller.py \
  --bundle-out /tmp/published_18_11_controller.json \
  --summary-out /tmp/published_18_11_summary.json
```

See [FASTEST_KNOWN_ALGORITHM.md](FASTEST_KNOWN_ALGORITHM.md) for the current
algorithm frontier and the remaining work needed to encode the implicit exits
and turn the symbolic skeleton into a concrete input-to-flip runtime.

## Reproduce

After [setup](#setup), run these additional checks from `archive/case-tree` with pytest installed.

```sh
python src/verify_published_certificate.py \
  data/published_18_11_certificate.txt.gz

python src/check_gp_accounting.py data/gp_case_accounting.tsv \
  --singleton 18 --block 24 --flip 11

PYTHONHASHSEED=0 python src/audit_full_coverage.py
PYTHONHASHSEED=0 python src/audit_observation_marginals.py
PYTHONHASHSEED=0 python src/audit_observation_role_universe.py
PYTHONHASHSEED=0 python src/audit_forward_pass.py

pytest -q tests/test_published_certificate.py tests/test_gp_accounting.py \
  tests/test_coverage_audit.py tests/test_published_controller_compiler.py
```

The full coverage command is expected to exit 0 with `VERDICT: CLEAN`. The
forward command should also pass.
