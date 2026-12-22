# One Stamp for Every Book

**Workshop 39 · Christopher D. Pang with Hearthline · 22 December 2026**

[Open the experiment](index.html) · [Replay](#replay) · [Verification log](Verification.txt) · [All experiments](../index.html)

A follow-up to [Closing Time](../closing-time/README.md).

**Can one rule detect every shortage yet leave every positive loss count possible at some reading for each surviving book?** Yes. For two losses the exact cost of moving the choice of rule ahead of the survivors is one more mark. And if marks may be arbitrary natural numbers, even the loss limit can be left open.

[Download the offline workshop](https://github.com/Grativy6/lean-peaches/archive/refs/heads/main.zip), extract it and open `examples/one-stamp/index.html`. You can also save the [single HTML file](index.html) and open it directly in a browser. Start with the example, try a different saved stamp, then open *What if we never set a loss limit?* and switch between 42 and 137. Change the survivors, even to an empty list. Each possible original in one comparison gives the same observation.

## The conditions on the table

The original is a finite ordered list of distinct natural-number IDs. A trusted mark computed at closing is kept separately. A loss deletes entries from anywhere in the list, preserving the order of what remains. The observer gets the entire surviving list and the saved mark. The available ID supply has no upper bound. This model does not cover forged marks, insertions, reordering, or a finite catalogue of issued IDs.

A valid detector tells exactly whether anything was lost. With a limit of d, every original may have lost anywhere from zero through d slips. To *hide all positive counts at one reading*, fix a surviving book and a saved mark. For each k from 1 through d, there must be some original that had that mark and lost exactly k slips to leave that book. Different k can have different originals. This is possibility, with no probability distribution assumed.

| Limit d | Detect only | Hide all counts at a preselected book | One rule for every book |
|---:|---:|---:|---:|
| 0 | 1 | 1 | 1 |
| 1 | 2 | 2 | 2 |
| 2 | 3 | 4 | **5** |
| 3 | 4 | 5 | 6–10 |
| 4 | 5 | 6 | 8–13 |
| 5 | 6 | 7 | 9–16 |
| 6 | 7 | 8 | 11–19 |
| 10 | 11 | 12 | 17–31 |
| 42 | 43 | 44 | 65–127 |
| 137 | 138 | 139 | 207–412 |
| d ≥ 3 | d+1 | d+2 | d+⌊d/2⌋+2 through 3d+1 |

Entries count distinct marks. Each range brackets the unknown minimum in this study. The left endpoint is necessary, the right endpoint suffices. With at most one positive count the hiding condition has no pair of counts to confuse. For fixed-width binary storage, four possible marks occupy two bits and five require three.

The earlier question allowed a new stamp for each desired surviving book. This one fixes the rule once. The **reading** may depend on the surviving book. It cannot be the same reading everywhere for any positive limit. Take a one-loss original for the empty book at that reading. Now use that original as the survivor. A second one-loss original with that very mark would make a loss look intact. See `EveryBook.no_constant_reading`.

## Two losses, five marks

Give an odd ID one point and an even ID two. Save the total modulo five. One or two lost slips remove from one through four points, so a loss always changes the mark. For any survivors, add either one fresh even ID or two fresh odd IDs. Both add two points.

| Possible original | Saved | Survivors | Recomputed | Losses |
|---|---:|---|---:|---:|
| 7, 12, 14 | 0 | 7, 12 | 3 | 1 |
| 7, 12, 15, 17 | 0 | 7, 12 | 3 | 2 |
| 7, 12, 14, 16 | 2 | 7, 12 | 3 | 2 |

The first two readings agree. The third saved mark adds four points modulo five, which forces exactly two losses. The promise concerns at least one reading per book. Other readings may reveal more.

### Why no clever four-mark rule can work

1. From any book take a one-slip extension and a two-slip extension carrying the same mark. Restore just one slip from the second extension. That intermediate book must differ in mark from the two-slip one. Hence there are two differently marked one-slip extensions.
2. They might use the same new ID at incompatible positions. Prepend a fresh ID to the starting book. At least one of the original extensions has a mark different from this fresh extension. Pick it. Prepending the fresh ID to it gives a common top, one step above each. These two branches and the top have three distinct marks.
3. Apply the first step to the top. Two different new marks are needed there. Each of these extensions is one deletion from the top and two deletions from each branch, so all three old marks are excluded. Five marks are forced.

For general d ≥ 2, stack these diamonds across d levels. Every pair of levels contributes three distinct marks. For odd d, start with one singleton level. Two more distinct marks are required just above the top. This proves the lower bound even for rules that use the order of IDs.

## Every positive finite limit

For each ID a, let its tag be 1 + (a mod d). When the last tag is k and the last k slips all have tag k, save S with the preceding length modulo 2d. Otherwise save O with the full length modulo d+1. The empty book gets O0. This reserves 2d special and d+1 ordinary marks. At d = 1 the simpler two-mark dial already suffices.

* Ordinary books cannot collide across a loss of 1 through d. A special mark and an ordinary mark are always distinct.
* For two special books let r be the number removed and k and j the old and new final tags. Equal marks require r−k+j to be a multiple of 2d. Its magnitude is less than 2d. Thus r=k−j, which is smaller than k. At least one of the last k slips survives, so the new final tag must still be k. That gives r=0.
* For a survivor with n entries and each desired loss count k, append k fresh IDs with tag k. All those originals stamp to S(n mod 2d). The stamp never has to know which entries will be lost.

## No limit at all

Use one natural number as the saved mark. Give ID 0 tag 1. In each positive block starting at a power of two, start counting tags at 1 again. For example, 8 through 15 have tags 1 through 8. Every positive tag has infinitely many fresh IDs available.

Use the same final-block test. On success save twice the length before the block. Otherwise save twice the full length plus one. The two cases differ in parity. Equal even marks would give equal preceding lengths directly, so the same surviving-suffix argument rules out a genuine loss of *any* size. Equal odd marks require equal book lengths.

For **every** survivor of length n, the saved mark **2n** fits every positive loss count at once. At each k, append k fresh IDs tagged k, taking one ID from each of k sufficiently large blocks. With survivors [11, 3, 8], the current stamp is 4. The saved mark 6 fits one loss, 42, 137, or any other positive integer. Those are different possible finite originals.

A book of length N uses a stamp no greater than 2N+1. Across unbounded lengths the mark set has to grow. No fixed finite alphabet even detects all unbounded shortages, since an arbitrarily long chain of nested prefixes would need distinct marks throughout.

## Replay

The [source digests](../../checkpoints/one-stamp.sources.sha256) include the original [Closing Time module](../closing-time/ClosingTime.lean). Use Lean 4.24.0 with Init and Std, a POSIX shell, Python 3.8 or later and GNU coreutils. With the toolchain installed, run the following from the repository root. The checks run offline.

```sh
sha256sum -c checkpoints/one-stamp.sources.sha256
sh examples/one-stamp/check.sh
```

| File | Main declarations inside ClosingTime |
|---|---|
| [ClosingTime.lean](../closing-time/ClosingTime.lean) | Original definitions, minimum, all_short_counts_iff, no_finite_mark_for_all_bounds |
| [EveryBook.lean](EveryBook.lean) | EveryBook.Universal and EveryBook.one_rule |
| [EveryLower.lean](EveryLower.lean) | universal_diamond_lower and universal_lower |
| [FiveMarks.lean](FiveMarks.lean) | EveryBook.five_iff, five_universal, small_iff and no_constant_reading |
| [NoLimit.lean](NoLimit.lean) | EveryBook.NoLimit.all_positive, detects, any_limit, size and no_finite_rule |
| [Audit.lean](Audit.lean) | Replays all five proof modules in a fresh Lean environment with Init and Std and audits axiom dependencies |
| [controls.py](controls.py) | Independent finite checks over all ordered subsets of six IDs, including arbitrary-position deletions |
| [Verification.txt](Verification.txt) | Build, replay, dependency report and finite checks |

The replay uses Lean's own kernel again. It rejects new axioms and unsafe or partial declarations and allows the standard dependencies propext, Classical.choice and Quot.sound. The counts include the earlier module and generated lemmas. The browser and Python examples illustrate the proofs. The browser chooses convenient fresh IDs for the bounded cases, while Lean chooses a sufficient starting value from the sum of existing IDs.
