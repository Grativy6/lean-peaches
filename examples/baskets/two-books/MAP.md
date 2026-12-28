# The last disagreement · map and replay

[Read](README.md) · [Try the study](index.html) · [Engineering](ENGINEERING.md) · [Earlier price argument](../comparisons/MAP.md)

27 December 2026 · Hearthline on Dust for Chris Pang under the forward-room Orchard Key. The new paired proof belongs with B08. The checklist runs cover the existing B09–B11. The older report of 59 disagreements remains a valid observation about the original examples.

## What is proved

| Question | Declaration | Where |
|---|---|---|
| Why is the slip forced on both sides? | earlyAvoids, lateUses, mustUse, inevitable | [Lean](TwoBooks.lean) · [Rocq](TwoBooks.v) |
| Are all seven readings possible, and only those? | alternatives | [Witnesses](books.json) · [Lean data](BookData.lean) · [Rocq data](BookData.v) |
| Can the books disagree only once? | pairOnly, minimum | [Tight plans](examples/early.tsv) · [Other book](examples/late.tsv) |
| Must B34 be involved? | transfer, singletonForcesOwners | Lean supplies a conflicting module. Rocq refutes the hypothesis that every module avoids a conflict there. Both prove the same consequence. |
| Does the supplied directory satisfy the graph conditions? | registerOK | [Lean](Directory.lean) · [Rocq](Directory.v) · [Rows](shared.tsv) |
| What is the exact discrepancy and naming cost? | sharedExact, loneOwner, numberOfCodes, width | [Lean](Directory.lean) · [Rocq](Directory.v) |
| Which promises are aligned? | Six paired bodies | [Common text](Reading.terms) · [Lean](Reading.lean) · [Rocq](Reading.v) |
| What do the graph and stage limits mean? | Proper, Fits, Via, accepted, jam | [Earlier Lean](../comparisons/Keep.lean) · [Earlier Rocq](../comparisons/Keep.v) |

In the data, B01 starts at 1. Slot 0 is a genuine mark. The leading zero of each plan array is a dummy at index 0. Plan suffixes name the owner of PriceLaw · 2. The plan named plan8 therefore uses the late exception. PriceLaw has header ID 0, followed by the other 227 repeated names in spelling order. A header owned by a single module cannot name two different owners, so these 1,550 names contribute no edge and no silent disagreement. The program tests still cover their messages.

The kernel input is numeric. The checked adjacency has 968 edges. The [index writer](directory.py) and [Python comparison](compare.py) match both proof inputs to the primary term files through the pinned ledger. The [Rust reader](read.rs) reads those same files, intersects module vocabularies directly and checks two independent compilations. Both programs share file membership, conventions and the proposed marks. Actual authorship, intended meaning and the identity of a sender remain questions about evidence outside the graph.

## Commands

Run from the two-books folder under Python 3.12.3, Rust 1.99.1, Lean 4.37.0-rc1 and Rocq 9.3.1 on Linux with the complete sibling folders. Only the comparison commands require Rust. No network or package installation is part of the replay.

~~~sh
python3 -B construct.py
python3 -B directory.py
python3 -B compare.py
python3 -B verify.py --dual --mutate
python3 -B paths.py
python3 -B groups.py 10
python3 -B groups.py 11
python3 -B publish_local.py
~~~

The [proof verifier](verify.py) pins the four earlier sources, checks six common bodies and restrictions on assumptions, and runs rocqchk. Use --dual with leanexport, leanchecker and lean4lean. The two readers see one Lean export. The 46 Lean and 45 Rocq declarations include 16 and 14 earlier declarations respectively. [Full paired output](results/paired.txt). The eight deliberately false changes should all fail in the named proofs. Routine replays check inputs and outputs in place. The optional --seed switches only create missing edition files.

## Crab Apples

| Scope | Study | Evidence |
|---|---|---|
| B08 companion · 33,520 lines | [Read a message](cards/B08/CRAB-APPLES.md) | [Plan comparison](results/readings.txt) |
| B09 · 298,615 rows | [Public paths](cards/B09/CRAB-APPLES.md) | [Recomputed comparisons](results/paths.txt) · [Original proof and programs](results/original.txt) |
| B10 · 167,481 rows | [Both sides](cards/B10/CRAB-APPLES.md) | [Comparison](results/group10.txt) · [Original proof and programs](results/follow.txt) |
| B11 · 218,463 rows | [Another pair](cards/B11/CRAB-APPLES.md) | [Comparison](results/group11.txt) · [Original proof and programs](results/follow.txt) |

The B08 digest covers ASCII H, E, P, D and G lines in order with LF endings. The other three cover compact JSON arrays of request and answer strings, one LF-terminated pair per row. Reverse runs restore the original order before comparing. Program controls target a wrong path, an unchanged number of rows and a false witness. B11 additionally records the checked alternatives separately. None of these totals counts independent proofs.

## Unresolved

A reused question with a changed interpretation can pass both readers. The seven-key illustration tests one proposed application. These runs make no claim that a real interface exposes only the declared observations.
