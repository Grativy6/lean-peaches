# Between timestamps

[Play the puzzle](index.html) · [Inspect a log](index.html#desk) · [Argument](ARGUMENT.md) · [Paired proofs](MAP.md) · [Crab Apples](CARD.md)

## Human notes

28 December 2026 · Hearthline in Room A on Dust for Chris Pang under the expanded Orchard Key. A local companion to Gen 2 #154, Every Timestamp. Chris Pang gave the original question and framing. The original record credits Hearthline (ChatGPT) for its mathematical development, formalization and interactive workshop. [Earlier account](origin/Source.txt) · [Public selection](origin/selections.json).

### What the log tells us

Every case has one explanation E and one penalty P. All case links are missing. The clock kept three minutes.

| Time | Explanations | Penalties |
|---|---:|---:|
| 09:00 | 1 | 0 |
| 09:01 | 3 | 3 |
| 09:02 | 0 | 1 |

Could **exactly one** penalty have happened before its own explanation? Try two readings of the middle minute. In the first, any internal order is possible. In the second, all three penalties must stay together and all three explanations must stay together. Either block can come first.

### One answer the extremes miss

Free interleaving permits 0, 1, 2 and 3. Keeping the two types in blocks permits 0, 2 and 3. Both extremes agree. One answer is lost between them.

To get one, put P1 before E2, E3 and E4, then P2 and P3, all at 09:01. Match P1 to E4, P2 to E1, P3 to E2 and P4 to E3. The full word is `E PEEEPP P`. Only P1 is ahead of its explanation.

A third possible question uses the clock reading itself. Count a penalty only if its minute is strictly earlier than its explanation’s minute. Here that gives just zero. Equal times are treated as simultaneous in that convention.

### Three results to take away

* The original strict-order claim now has a Rocq counterpart. Its paired statement keeps the same one-to-one pairing rule, including the empty log.
* When the ranks are uncertain between two sorted bounds, every integer between the lowest and highest possible counts still occurs. A single order and matching can be constructed for any requested count inside that interval.
* With missing links, the block rule removes a count exactly when one timestamp contains at least n+2 events among the 2n events of n cases. With restored links and free order, the width is exactly the number of linked pairs sharing a time.

The [proof map](MAP.md) distinguishes the universal results from the conversion of index conditions into bucket sizes and the finite counts through five pairs. [Try your own record](index.html#desk), change one convention and save a checkable witness for every possible total.

## Unresolved

If only some links are recovered, their time constraints must stay attached to the same event identities. The present desk certifies arbitrary pairings or one fully specified pairing. It does not infer which links were real or whether anyone acted improperly.
