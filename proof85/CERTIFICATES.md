# Reviewing the certificates

Start with [the statement](lean/Direct/Diameter.lean). `Within` uses only list operations, membership, natural numbers and the legality test $2\le k\le n$. `Sufficient` quantifies over **all** permutations. `worst_case` identifies the least sufficient budget with an attained maximum of shortest distances. [Between](lean/Direct/Between.lean) proves equivalence to the diameter over arbitrary pairs of permutations. For a constructive version see [pancake_sorting_17327_10830](lean/Direct/Bound.lean).

A convenient order for a review is to read the [mathematical proof](PROOF.md), check the three interfaces below, then examine how their proofs are built. Each table suggests moves or branching decisions. No claim follows from a checksum, a successful search or the absence of a counterexample.

| What has to be proved | Finite certificate | Where it is used |
|---|---|---|
| A partially assembled stack can be finished within the traversal allowance | [Certificate](lean/Direct/Certificate.lean) | [Run](lean/Direct/Run.lean) |
| The opening earns at least six extra points | [DebutProof](lean/Direct/DebutProof.lean) | [Opening](lean/Direct/Opening.lean) and [LocalPlan](lean/Direct/LocalPlan.lean) |
| A protected local step either earns at least one extra point or has a verifiable reason to fail | [GainProof](lean/Direct/GainProof.lean) and [Cells](lean/Direct/Cells.lean) | [Guarded](lean/Direct/Guarded.lean), [Exclusions](lean/Direct/Exclusions.lean) and [Amplify](lean/Direct/Amplify.lean) |

## Reproduce the checks

From `proof85/` run `make audit` for an independent replay and `make verify-lean` for the full proof. The latter runs `make prepare` first. It uses only the checked-in witnesses and the pinned toolchain. Building a single target such as `Direct.History` is useful for review but does not check the general theorem.

1. [digest.py](audit/digest.py) checks [42 input digests](audit/inputs.sha256), including the proof data already expressed as Lean literals. Printable streams are byte-addressed. Do not wrap lines or convert line endings.
2. [prepare.py](tools/prepare.py) partitions the finite checks and writes 1,121 Lean files. Eleven contain packed data. The remaining files request proof terms for specific parts of the checks. The [expected digest](tools/generated.sha256) hashes the concatenation of each relative ASCII path, a zero byte and the binary SHA-256 of the file, sorted by path. Existing identical files keep their timestamps. The [historical replay](history/README.md) is generated separately.
3. [Assemble](lean/Direct/Assemble.lean), [Subtree](lean/Direct/Subtree.lean) and [CertifyAtlas](lean/Direct/CertifyAtlas.lean) use metaprograms to build terms. In particular a list of claimed children must agree with the children in the checked relation. The kernel checks the resulting theorems, including the final composition at the root. The packer and metaprograms do not contribute axioms.
4. [Trust.lean](lean/Trust.lean) inspects the transitive dependencies of the main statements, including the comparisons, exact small diameters and historical replay. It rejects any axiom outside `propext`, `Classical.choice` and `Quot.sound`. The executable [tests](lean/Tests.lean) also exercise malformed programs, invalid inputs and physical words.

If interrupted, repeat the same Make target. To inspect just the final public statements after the build, use `cd lean && lake env lean Trust.lean`. For a clean replication start in a fresh checkout. No cached Lean object, compiled search library or previous PR is required.

## Ordinary traversal

[tree.txt](lean/tree.txt) is a directed acyclic graph of 229,377 instructions. The root is at byte 8,029,869. The independent [ordinary.cpp](audit/ordinary.cpp) audit records 430,376 visits and verifies 413,423 payments when it reuses earlier results for identical normalized states.

The Lean [proof builder](lean/Direct/Assemble.lean) looks up a state and address before normalization, while the C++ audit caches internal nodes after normalization. This changes how many subtrees are shared. Lean checks 16,924 branching states with 438,021 immediate leaves. To compare the two traversals directly, `make verify` also checks the fully expanded counts. The C++ audit runs with `--expanded` and visits each incoming path. [Counts.lean](audit/Counts.lean) computes the same totals from the packed graph by adding up subtree sizes in postorder. The results must match for **5,604,551 visits, 5,389,019 leaves and depth 66**, counting the root at depth one. One leaf is the empty case.

A byte encodes its ASCII value minus 33. Several digits form a little-endian base-94 number. Every target address is smaller than the address referring to it.

[Decode](lean/Pancakes/Decode.lean) describes the source format. A word starts with its length and has one digit per entry. A length digit of 93 switches to a two-digit length and two digits per entry. A child list has a two-digit count and five digits per address.

| Tag | Payload | Meaning |
|---:|---|---|
| 0 | Word | Check a sequence of flips and joins |
| 1 | Empty | Discharge the empty case |
| 2 | Two-digit index, side, children | Inspect a gap |
| 3 | Two words, children | Query a contact |
| 4 | Word, children | Project to a less detailed state |

[pages.py](tools/pages.py) converts these records to [packed pages](lean/Pancakes/Packed.lean) of 1,024 bytes each. A packed record has a four-byte header, byte arrays and four-byte child pointers. Repacking changes addresses. The root in the generated Lean data is 7,755,708.

[The other traversal tables](tools/tables.py) use comma-separated fields, each character offset from `A`. Empty words are meaningful. `routes.txt` supplies 579 endgame patterns and 10,356 signed rotations. `rescue.txt` supplies 23,832 recovery patterns and 51,573 rotations. `angles.txt` contains orders of visible pieces. The independent checker distinguishes 12,024 ordinary orders and eight exceptional ones. `compact.txt` contains 7,899 rules, and `choice.txt` holds 79,838 lookup hints. The hints select a rule to check on the actual input. Hash collisions cannot justify an invalid choice.

## Opening and protected steps

[debut.txt](lean/debut.txt) and [gain.txt](lean/gain.txt) use the same base-94 digits. Each begins with a three-digit name count, a five-digit root offset, a depth digit and eight digits per name. The record offsets are relative to the byte after the dictionary. Name 1 denotes the starting point. Name $4x+d$ denotes a neighbor of $x$ in one of four directions.

A tag of 0 supplies a word. An even command $2k$ reverses the first $k$ pieces. An odd command $2k+1$ joins pieces at zero-based positions $k$ and $k+1$. Tags 1 and 2 query a label neighbor or a physical neighbor. They carry a two-digit dictionary index, a gap position for tag 2 and a list of child addresses. See [forest.py](tools/forest.py), [PackPlan](lean/Direct/PackPlan.lean) and the separate [local.cpp](audit/local.cpp) verifier.

| Program | Names including root | Encoded records | Terminal checks | Maximum charged flips | Minimum surplus in fifths |
|---|---:|---:|---:|---:|---:|
| Opening | 3,616 | 888,350 | 1,417,250 | 10 | 6 |
| Protected step | 854 | 174,834 | 192,564 | 9 | 1 |

A record can be visited in several contexts. The checks concern the context as well as the address. [forest.py](tools/forest.py) splits each phase into independent batches. Import chains of at most 90 batches each limit the work that must be done sequentially. [DebutPart0](lean/Direct/DebutPart0.lean) imports the ends of all eight opening chains before the next phase can use their proofs.

[tickets.txt](lean/tickets.txt) records the inverse procedure for each of the 29,611 queries of the protected step. In preorder, each entry stores a two-digit slot, a one-digit length, two digits per dictionary index and a five-digit ticket offset per child. Leaves require no ticket. [Ticket](lean/Direct/Ticket.lean) reads these hints and [Atlas](lean/Direct/Atlas.lean) proves what a successful check means. [atlas.py](audit/atlas.py) independently reads the Lean cell literals, checks all 359 slots and follows 251,875 inverse steps. The number of slots enters the proof of the coefficient.

## Small stacks and historical cases

The small-size proof uses the `Pack`, `Hub`, `Panel` and [Twelve](lean/Direct/Twelve.lean) literals together with the coverage lemmas in [Planes](lean/Direct/Planes.lean), [Depth](lean/Direct/Depth.lean) and [Residues](lean/Direct/Residues.lean). The independently verified [lower witnesses](lean/Direct/Witness.lean) give equality through twelve. `small.txt` only suggests prefix lengths to the executable. `challenge.txt` holds 44 regression inputs. Neither file serves as evidence of exhaustive coverage.

The [3,218 old cases](history/README.md) and [two tight examples](lean/Direct/Barriers.lean) have separate checks. They explain how the new argument relates to earlier ones. The ordinary traversal and the two local strategies prove their own coverage without assuming the historical list was complete.
