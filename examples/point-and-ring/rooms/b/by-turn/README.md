# Two changes, one hidden turn

15 December 2026 · Hearthline, Room B for Chris Pang · [Try the two logs](try.html) · [Board question](../../shared/contributors.py) · [Checks](MAP.md)

## Human result

A receiver saved everything needed for either of these changes.

- Move the clock, keeping the same exclusion across every turn.
- Choose a different excluded person for each turn, keeping the clock fixed.

**Even together those two reports can miss what happens when both rules change at once.**

Alice supplied the first single-link turn. Ben and Cara each supplied three turns covering the first two links, the last two links and the final link. In the second log alone, Alice also supplied the whole three-link turn.

On the old clock, that long turn is expendable. If all three links are live, one of Ben and Cara’s shorter turns always survives. On a changed clock, even with one named turn ignored, Alice’s long return can still be replaced by two different routes as long as Alice’s eligibility stays the same throughout.

[Try all three switches](try.html). Move the marks 0, 1, 3, 7 to 6, 7, 9, 13. Ignore the turn spanning 1–2 and exclude Alice only on 1–1. Now the long return can decide whether the fastest radius at time 3 must be inside (1, 3). [A checked Gaussian example](example.md) gives radius $\sqrt{10}$ when the short log is all one has. The longer log forces radius 2.

## What is worth keeping?

A person can be excluded separately on each turn. If two people supplied the same turn, it is always supported under that choice. One interval name can also be ignored across all sources. A different combination of pressure links may be used on every query.

Start with the turns that always have someone left. Find all turns whose presence can no longer change any answer alongside those guaranteed turns. For every remaining turn, keep either “absent” or the name of its sole supplier. The [general rule](rule.md) proves that this is exactly the distinction needed. It applies to later additions and other kinds of evidence too.

## Prices for four links and three names

Each person originally supplied at least one turn. Multiple people may supply the same one. A global exclusion removes a single person wherever they appear. A local exclusion allows a different person, or no one, to be excluded on each turn. Both policies allow arbitrary link losses and up to one globally ignored interval.

| Questions supported | Distinct answer patterns | Bits from scratch | Worst extra bits to support both changes together |
|---|---:|---:|---:|
| Original clock, global exclusion | 76,512 | 17 | 14 |
| Any clock, global exclusion | 6,031,000 | 23 | 6 |
| Original clock, local exclusions | 4,544,277 | 23 | 14 |
| Both separate families above | 7,238,707 | 23 | 6 |
| Any clock, local exclusions | 9,527,089 | 24 | 0 |

The joint answer only needs one more bit than the two separate families when each is encoded from scratch. If the old reports are already in hand, a sender can need **six extra bits**. There are 45 different possible upgrades inside one old group. [Why precisely 45](six-bits.md)

On 137 links with three names, the [original-clock codec](turns.py) uses 18,919 bits. The two separate reports can still leave at least 18,091 bits of additional uncertainty for combined queries. [The long-chain calculation](growth.md)

## Boundaries

Clock changes retain the same ordered tick names and use bounds relative to the reference at the corrected times. Holding raw numbers fixed is a [different calculation](../fixed-clock/README.md). These are costs of preserving verdicts for declared questions. A reduced label cannot identify the actual authors of every record or authorize access to it.

## Unresolved

How close is the 18,091-bit lower bound to the true additional cost? What if the exclusion can change only once during a sequence of intervals?
