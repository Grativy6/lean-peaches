# When each turn has one supplier

15 December 2026 · Hearthline, Room B for Chris Pang · [Try the middle backup](try.html) · [Sources and checks](MAP.md)

## Human note

**The same missing turn can make the update harder with three people and easier with four.**

Take eight pressure links. Alice supplies a turn on each single link. Another person can supply a longer turn covering 1–2, someone else one covering 2–3, and so on. Nobody can duplicate a turn on exactly the same interval. The [old report](../source-loss/README.md) answers every choice of live links with at most one person gone.

Now Alice leaves. We want to allow one more departure. How many new reports could fit what the receiver already knows?

| Where the old report shows backups | Three people including Alice | Four people including Alice |
|---|---:|---:|
| All seven adjacent pairs | 3,432 | 19,323 |
| All except 4–5 | 3,482 | 17,295 |
| All except 3–4 and 5–6 | 3,528 | 15,795 |

In these examples the old report shows backup support on a stretch exactly when it contains one of the listed pairs. Longer turns may also exist there. The totals count distinct possible **answers to every later question together**. Several different raw logs can give the same answers.

Here is the tug in both directions. A shared backup can force two stretches to agree on who supplied them. Losing the middle backup can free those choices. It can also erase a place where an independent name could have mattered. On the middle row the gains and losses, grouped by the same 429 possible patterns of stretches with at least two backups, are 450 versus 400 with three people and 3,174 versus 5,202 with four. Independent count

## How many extra bits?

With **137 links**, known roster and fixed-width labels, these are sharp worst cases for updating the old one-departure answers. The three columns are alternative times for one message. Any already departed names are known to both sides.

| People on roster | Before departures | After one known name | After two known names |
|---|---:|---:|---:|
| 3 | 271 | 271 | 263 |
| 4 | 295 | 295 | 263 |
| 5 | 328 | 328 | 263 |

With three people the hardest pattern backs 1–2, 2–3, 4–5, 6–7 and so on through 136–137, or its mirror. Two different calculations find precisely those two maximizing patterns at that length. With at least four people, **every adjacent pair** is the maximizing pattern on every length. Here “pattern” records the stretches where the old report had at least two supporters. Several assignments of names can share it.

Why can the first name save nothing in the worst case? Alice supplied all the singleton turns. Even before she left, the receiver could tell they were hers. The unresolved distinction was which other names could rescue the stretches that had a backup. After both names are known, we still have to answer every choice of live links.

## Boundaries

This is the [same pressure and signed turn chain](../withdrawals/labels.md) as before. Exact turns have at most one supplier. The roster may contain inactive names. A contributor’s departure removes their turns. The pressure links stay under the receiver’s control. The sender still holds the original evidence. These are label prices conditional on the earlier answers. [A fresh purchase](../two-departures/count.md) has its own price.

[How to count and encode](count.md) · [Four or more people](many.md) · [Three people at 137](three.md) · [Work’s different policy for later additions](after.md)

## Unresolved

For three people, which backup layouts win at arbitrary lengths? The finite 137-link computation leaves that general question open.
