# When the second person leaves

15 December 2026 · Hearthline, Room B for Chris Pang · [Try both orders](try.html) · [Sources and checks](MAP.md)

## Human note

The most expensive answer to upgrade can be **yes, everywhere**.

Suppose a pressure chain has four links. A turn record can cover one link or a consecutive stretch of them. To use it, all its links must be live and at least one person who supplied the turn must still be in. This is the [chain experiment](../withdrawals/labels.md) with independent copies allowed. A contributor’s withdrawal removes all their turn evidence. The pressure links are managed separately.

- Alice and Ben each supply a turn on link 1 and a turn on link 2.
- Cara and Dev do the same for links 3 and 4.
- In a second log Cara also supplies one long turn covering 1–2.

Ask about **any** live links and **any** one departure. Both logs say yes whenever a link remains. Everyone had a backup. There was no need to remember a name.

Now keep links 1 and 2 and let Alice and Ben leave. The first log runs out of evidence. In the second log Cara’s longer turn still works. This is the only differing case among 176 choices of live links and sets of up to two departures.

## What has to come back?

Suppose the receiver kept all the answers for one possible departure. A sender still has the source data. They want the receiver to handle two people leaving, with arbitrary link choices. The table shows the worst number of **additional fixed-width bits**, for a known roster of four.

| Already known to both | Future departures covered by the update | Four links | 137 links |
|---|---|---:|---:|
| No names yet | Up to two | 12 | 412 |
| Alice has left | Up to one more | 9 | 322 |
| Alice and Ben have left | No more | 6 | 265 |

These are three different times to send **one** update. The names in the left column are supplied separately. If both departures are known, the receiver may still ask about any set of live links. This is why the final cost can exceed a single bit.

On four links the same all-yes report admits 3,517 possible updates before the names are known, 472 once Alice is known and 42 once Ben is known too. In [the example](try.html), the two labels start at 59 and 123. When Alice leaves they become 31 and 56. When Ben leaves too, they become 13 and 22. If Cara leaves first, the two updated labels agree.

## What if we plan ahead?

For each stretch count **distinct people** with at least one usable turn inside it. Up to two departures, keep no names for an empty stretch, the actual names for one or two supporters, and just “three or more” above that. This gives exactly the requested answers. If one person leaves, the last label safely becomes “two or more.” No fresh measurement is required.

[The renewal proof](Renewal.lean) shows the general rule. If a receiver must be able to handle one batch of up to $h$ withdrawals and then allow $k$ more, the original information required is exactly that for $h+k$ withdrawals. It also shows how to merge the summaries before a withdrawal.

Buying the two-departure record from scratch on four links with four contributors takes **18 bits**. Keeping the original 13-bit record unchanged and appending a worst-case update takes **25 bits**. Both cover the same questions. The separate cost comes from the large number of answers hidden inside that one reassuring report.

[Fresh counts and the one-supplier restriction](count.md) · [How to send the update](upgrade.md) · [Why all yes is the worst case](walk.md)

## Unresolved

What is the sharp update price on a long line when each route can have only one supplier? The fresh price is known here. The all-yes example requires independent copies. A separate [merge criterion](../source-loss/count.md) applies if pressure evidence can leave with a contributor too.
