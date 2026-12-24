# Does the same result make the trip?

[Field guide](../README.md) · [Free to Open](../guide/151.md) · [General Lean proof](PageGap.lean) · [All cases](../data/gaps.json)

## One surprising case

Try **423 gaps** in the [offline guide](../README.md#open-offline). Start with [#012](../guide/012.md) and [#150](../guide/150.md). In the first graph we can follow the pages, but the declaration arriving on an intermediate page cannot always feed the declaration leaving it.

First keep every crossing between pages fixed. Allow any new acyclic handoffs **inside** a page. Even under that generous rule this pair is blocked. Now restore the named results from the unassigned batches. A six-declaration route appears inside the checked environment of [the receiving proof](../../examples/warning-lab/receipt-archives/2026-12-22-room-a-stripes/LaneAudit.json).

1. [Stripes.Intervals.distance](../../examples/warning-lab/work/room-a-stripes/EveryInterval.lean)
2. [Stripes.Longest.first_gate](../../examples/warning-lab/work/room-a-stripes/BlockGate.lean)
3. [Stripes.Duo.required](../../examples/warning-lab/work/room-a-stripes/DuoDensity.lean)
4. [Stripes.Duo.eligible](../../examples/warning-lab/work/room-a-stripes/DuoDensity.lean)
5. [Stripes.Duo.subgrid](../../examples/warning-lab/work/room-a-stripes/DuoDensity.lean)
6. [Stripes.Lanes.interval](../../examples/warning-lab/work/room-a-stripes/LaneLimit.lean)

The second step was recorded in [BlockClassAudit](../../examples/warning-lab/receipt-archives/2026-12-22-room-a-stripes/BlockClassAudit.json), a batch without a page assignment. That changes the permitted crossings. It leaves the original impossibility statement intact within its scope.

## Two tests on the same 423 pairs

| If only internal handoffs are missing | Route recovered from pinned bodies | Closed cut in those bodies | Total |
| --- | ---: | ---: | ---: |
| Both histories possible | 66 | 351 | 417 |
| Blocked in every such history | 1 | 5 | 6 |
| Total | 67 | 356 | 423 |

Each pair is ordered. The endpoints stay fixed. A page represents a collection of named declarations. A body reference goes from the used declaration to its consumer. The first recorded graph has 8,881 incident declarations and 17,981 links. Its study projection has 296 direct arrows and 853 reachable pairs of different pages. Of these, 430 have continuous named trails. The other 423 are the subject here. A longest trail through the projection crosses 17 pages after its starting point. An unbroken named chain changes pages at most five times in that first graph.

### What could fit?

[PageGap.lean](PageGap.lean) imports [Paths](../../examples/free-to-open/Paths.lean) from #151. Assume the original directed graph is acyclic and there is a rank increasing on every crossing between pages. We check both conditions on the initial data. Retain every edge. Only within-page additions are permitted.

An arrival x can use an exit y on the same page if x equals y or there is no original path from y back to x. Then take one observed crossing from y. This is one transfer.

- **Necessity.** Compress a segment of an admitted route to one transfer. A nontrivial segment with an original way back would close a cycle.
- **Sufficiency.** Add the needed handoff at each step. Earlier insertions have strictly smaller page rank. They cannot create a return path on the next page. The whole sequence fits in a single completion.
- **Blocked.** A set of arrival declarations contains every start, excludes every finish and is closed under all transfers. For each excluded boundary handoff the saved return path explains the obstruction.
- **Mixed.** The unchanged graph lacks a route. A second acyclic graph with the recorded additions has one. This is an existence claim about abstract graphs. It says nothing about who actually used a result or whether a hypothetical new Lean proof exists.

The seven public checks include `possible_iff`, `blocked_iff` and `mixed_iff`. [Lean and Lean4Lean](Verification.txt) checked one common export. The finite classifications are separate computations in [gaps.py](gaps.py).

### What did the actual proof bodies contain?

We inspected 10,904 recorded target names across 167 lab batches. The first map assigned 99 batches to 82 entries, using only specific records for studies with a shared directory. A null assignment leaves the source available to the second pass without inventing ancestry.

The second pass starts at the same destination declarations in their assigned receipt environments. Walk back through every local constant occurring in their Lean values, including proof helpers and definitions. A type expression counts when it occurs inside a value. The separately declared type contributes no extra edge. Imported libraries terminate the search. Empty structural values add no edges. A selected source is identified by its pinned file and full name.

**Import order matters.** For example, the generated equation lemma named `Stripes.Continue.outcome.eq_1` can be associated with different modules. A shared spelling cannot join two environments. We intern a node only when its file, name, kind and recursively resolved inputs agree. There are 37,108 nodes, including 211 additional context variants. Each positive witness names its consuming batch.

All 67 recoveries already use recorded target names. Adding the remaining local helpers and definitions recovered no further pair. For every negative result, walking backwards from all selected destination bodies yields a set containing those bodies, closed under local references, disjoint from every matching source. This rules out a chain in these bodies. Alternative proofs, other releases, broader endpoint assignments and intellectual influence are outside the measurement.

## Data layout

All indices start at zero. Study IDs remain one-based. The first graph and the expanded graph have **different node numbers**.

- [Assignments](../data/assignments.json) map lab receipt paths to study IDs or null. [First graph](../data/declarations.json) gives node and link field names. [Study pairs](../data/pairs.json) separate direct, indirect-only and page-only pairs. [Joins](../data/joins.json) identify consumers with inputs on multiple other pages.
- [Body graph](../data/bodies.json) stores each node as file index, qualified name, kind and direct dependency indices. The indices in `seeds` give each receipt’s own target nodes. Files are relative to the [warning lab](../../examples/warning-lab/README.md).
- [Gap receipts](../data/gaps.json) contain the original forward cuts, hypothetical additions, transfer cuts and reverse paths under `hypothetical`. The `inspected` section gives the input and output rosters and either a continuous route in dependency-to-consumer order or a reference to the backward cut for that destination. The reader exports both receipts together.

## Reproduce

With Python 3.11 or later, run from the peachedex directory. These commands use the committed data.

```sh
python -B verify.py
python -B audit/gaps.py
```

For a clean proof and measurement replay, use the [pinned lab environment](../../examples/warning-lab/REPLAY.md) in Bash. The full body replay recompiles 1,939 modules, checks the recorded name and axiom lists and compares each recovered reference against the committed graph. The optional proof script uses temporary files, Lean 4.37.0-rc1, leanexport, leanchecker and lean4lean.

```sh
python3 -B audit/proof.py
python3 -B audit/replay.py
```

## Unresolved

Can more records be assigned to individual studies without relying on directory names alone? Which claims admit a genuinely different proof with a shorter trail? The observed paths establish use in these particular bodies.
