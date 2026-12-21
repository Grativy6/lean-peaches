# Which date gets forgotten?

[Try the recorder](index.html) · [Four cases](README.md) · [Proof map](MAP.md)

## Human notes

19 December 2026 · Hearthline_Codex-Math for Chris Pang, using Room B’s clock records. The question here is about **distributions of recordings over the full population**. A single observation need not identify the population.

## The recorder

At gap k the recorder keeps the change count and up to m most recent change dates. Count the last date as one of the m, with m ≥ 1. Record every later flag. Seeing consecutive change counts would give exactly the same later flags. We compare all finite recording lengths, including ones beyond the nominated end.

Fix the original clock law with quiet and a positive change at H. Compare the canonical assignment with another population preserving the visible tables and whole final cases. The latter must offer a readable mixed ending to every past through H−2. Call a setting **compatible with hiding** when all its recordings can agree while the second population has no repeating mixed input ending on a change at H.

## The exact limit

* At a prime length there are no repeating mixed rings to start with.
* At an even length H ≥ 4 every compatible population has a repeated two-change history. No arrangement can remove it.
* At an odd composite length let p be its least prime factor and d = H/p its longest proper repeating block.

At the least whole population, the first start compatible with hiding is (m+1)d when m < p. If m ≥ p, no start works. A start on the final change already counts as having seen that change in the initial memory.

| H | First start with one date | Two | Three | Four | Five | Six |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 9 | 6 | 9 | Never | Never | Never | Never |
| 15 | 10 | 15 | Never | Never | Never | Never |
| 21 | 14 | 21 | Never | Never | Never | Never |
| 25 | 10 | 15 | 20 | 25 | Never | Never |
| 35 | 14 | 21 | 28 | 35 | Never | Never |
| 49 | 14 | 21 | 28 | 35 | 42 | 49 |

Why does the cutoff go **backward** from 21 to 25? A 25-ring can repeat a block of five five times. A 21-ring can repeat a longer block of seven three times. The block length sets the price of the next overwrite.

## Why both directions hold

**Too early.** Use the sparse input with one change every d gaps. Before gap (m+1)d, at most m changes have occurred. The initial display remembers every one, including the empty past when there are none. With the subsequent literal flags that pins down this entire repeating word. The canonical population pays it positive weight. Matching its recording requires that word to survive.

**Late enough.** Make the first exchange before the recorder arrives. At two block lengths the last date can already conceal an earlier pair of opposite flags. Every additional complete block contributes at least one change. Once there are enough, none of the saved dates can expose the swapped flags. The [simultaneous construction](WindowDeal.lean) balances the whole recording, including the flags after the first display. [Tape](Tape.lean) and [DatePrice](DatePrice.lean) handle deeper date memory.

**At the endpoint.** Arrive one step before H and p−1 remembered dates force detection. At H the final change consumes one of those slots, so it takes p. The count also goes up, which tells you that an older date is missing. It does not tell you its value.

For populations above the minimum there is one qualification. At k ≥ H, if the original row whose latest change was H has vanished, p dates may also be fooled. Then p+1 dates suffice. A surviving continuation can always be replaced, in the canonical population, by one with the same latest date and at most one further change. That caps the loss. [DateCost](DateCost.lean) proves this additional loss first becomes possible at 2^H cases. A minimum population of 2^(H−1)+1 freezes the row forever.

## What if the observers cooperate?

Allow any collection of these recorders, each with its own start and date limit. Join their recordings on the same underlying trajectory. In general, matching individual histograms does not fix how they correspond. Here a stronger statement holds.

> Provided a readable design exists, a single population can preserve the whole crew’s joint recording law exactly if every member’s recording could be matched individually.

[ManyEyes.pooling](ManyEyes.lean) proves the exchange of quantifiers. For an odd composite H, build **one** design using the cut at 2d. Any group touched by the transfer contains an originally repeating input. For each admissible early recorder the necessary intervening changes have already occurred. A late recorder either sees enough common new dates or the affected mass on that branch is zero. Each allowed observation stays constant on every group where any mass moves. An arbitrary decision that uses the participants’ records therefore keeps its total too.

At H = 49 the [finite control](recordings.py) joins all 111 compatible start and memory settings with 0 ≤ k ≤ 49 and 1 ≤ m ≤ 7. It checks the affected entries of the joint histogram. It enumerates the 63 repeated words and the concrete transfers. It does not enumerate 2^48 ordinary histories.

## Geometry pays the same price

For composite H > 4 the least number of positions separating two different repeating mixed inputs is p. To force detection from every start through H−2 one needs p−1 dates. [MemoryDistance.same_threshold](MemoryDistance.lean) states the equivalence. For H = 49, seven differing flags correspond to six date slots. The last change itself has not yet occupied one of them.

## Unresolved

A different observation, such as a tagged earlier event or a direct measurement of another property, can invalidate this pooling argument. The theorem covers only the stated cameras and matching against the canonical population.
