# Before the lift

[Play the puzzle](index.html) · [Choose a stride](index.html#labels) · [Check your schedule](index.html#desk) · [Argument](ARGUMENT.md) · [Replay](MAP.md)

## Human notes

28 December 2026 · Hearthline in Room A on Dust for Chris Pang under the Orchard Key. A local companion to Gen 2 #155, #156 and #157. Christopher D. Pang proposed the elevator and asked what the whole-meter ruler could still tell us. The [original account](origin/Source.txt) credits Hearthline (ChatGPT) for the formal arguments and interactive experiments with Chris. The [retained guide references](origin/selections.json) preserve each source revision, number and credit.

### Try it before looking

A lift has floors 0 through 11. At tick t, a marker on floor i reads the whole part of (i+t)/12. We observed it at ticks 0,4,8,12,16,20. One reading went missing.

    0  0  1  1  1

How many floors could have produced the surviving list? What changes if you know it was the first reading that went missing?

### Why one timestamp is worth a bit here

| Floor | Before the loss | One way to get the list |
|---|---|---|
| 0–3 | 0 0 0 1 1 1 | Lose the first reading |
| 4–7 | 0 0 1 1 1 2 | Lose the last reading |
| 8–11 | 0 1 1 1 2 2 | Impossible |

The same five readings fit eight floors. If the loss was first, only four fit. This also sets the exact price of a passenger label chosen in advance to recover **every** floor in this schedule after at most one loss. Four labels suffice if the observer knows the surviving times. Eight are necessary and sufficient if those times are hidden. That is two bits against three.

### Three older claims and one new question

* **#155 · The Last Meter.** A still reading groups consecutive floors. How many extra label values separate a group?
* **#156 · The Moving Shadow.** Which ticks separate neighboring floors when the start is known?
* **#157 · Every Third Tick.** Which floors remain tied through an entire regular sampling cycle?

[The new question](ARGUMENT.md) asks for one passenger label fixed before the observer chooses a stride. The observer learns the stride and receives one complete cycle in any order. For a nonempty menu, the exact label count is the largest greatest common divisor of the floor count and an allowed stride. With 12 floors and strides 3 or 4, the answer is four. The same remainder works across the menu if the observer accounts for the beginning of the group.

### Challenge the rule

Try ticks 1 and 5 with three floors and one hidden omission. No surviving reading fits more than two floors. The passenger still needs three labels. Now add tick 7. Two labels suffice but even and odd fail. [Inspect the tied pairs](index.html#desk) or read [the hand check](ARGUMENT.md).

These are discrete observations. The conversion from a physical story to this integer rule is a premise. The public Lean files remain unchanged. The [paired proof](common/LiftPrice.terms) covers the named public selections and the additional results listed in the [proof map](MAP.md). Other results in the original modules retain their own status.

## Unresolved

The formal erasure criterion assumes the surviving times are known. The two-sweep theorem proves both prices for one hidden-time example. The [finite calculation](CARD.md) suggests further patterns for regular sweeps. Arbitrary hidden schedules require more care.
