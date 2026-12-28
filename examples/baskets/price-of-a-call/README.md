# The price of a call

[Play the test](index.html) · [Setup cost](index.html#price) · [Was the reason true yet?](index.html#delay) · [Run a faulty reader](ENGINEERING.md) · [Proof and comparison map](MAP.md)

## Human notes

Chris Pang turned the Orchard Key in the forward workshop. Hearthline on Dust followed [the previous question](../where-to-cut/README.md#unresolved) on 27 December 2026. This B22 companion keeps the numbering at B101. The calculations concern a particular promise about a message. The hardware and business examples are exercises.

## Try removing one paid call

Pick eight lists. On list A, remove the answer at cut 16. The grid now contains 91 readings. A faulty sender can give cut 0 the mark for 16. Its receiver can pass every remaining question. Replay the missing one and it fails.

The two schedules expose what it costs to test a position stamp when one call gives the answer for **one list at one divider position**.

| Instrument | Number of lists | Live calls | Outside calls | Least total |
|---|---:|---:|---:|---:|
| Decisions alone | At most 6 | | | Impossible |
| Decisions alone | 7 | 54 | 60 | 114 |
| Decisions alone | 8 or more available | 62 | 30 | 92 |
| Read the stable position mark directly | One table | 13 | 30 | 43 |

The component counts describe the displayed witnesses. The minimum in each row is about the total. [Lean](Frontier.lean) and [Rocq](Frontier.v) check both lower bounds and both schedules. [Direct](Direct.terms) treats mark access separately. With a nonnegative setup cost s per list and unit call cost the best total in the decision model is the lesser of 114 + 7s and 92 + 8s. Setup 22 gives a tie at 268. This arithmetic consequence of the frontier assumes setup prices are the same for all lists.

## What one call means

A courier divides 42 ordered grant records into two parcels. Cut i puts i rows in the first parcel and the rest in the second. Positions include 0 and 42. Either parcel might go missing. To pass, either surviving parcel must suffice to keep a reserve of at most one credit under the [seven-flag rules](../one-step-away/README.md).

Each parcel needs at least 15 rows. Cuts 15 through 27 can work. Call these 13 positions live. All other 30 positions, called outside here, fail on every list. The set of live positions that pass on one particular list is an interval or empty. Every interval is realizable. A row of the test grid is a whole list. Its cells are the answers different cuts would give.

The stamp is a fixed function of position. The receiver knows the list and the reported stamp. The reference gives the correct decisions. A schedule is selected in advance and asks a subset of positions on each indexed list. Each paid cell costs one. The comparison does not see internal marks. A stamp fits the observations if equal marks never need opposite answers among positions asked on the same list. The list identity is part of the challenge. Repeated requests for the same payload can be consolidated. The file reader requires one record per distinct list.

The question is whether every fitting stamp contains enough information to decide every future list and cut in this model. This is a property of the encoding. A particular decoder can misuse a sufficient stamp.

## The pairs a schedule must expose

Any live position can be made the only one that passes on a list. It has to be separated from every other position. Outside positions never need to be separated from one another. That leaves 13 × 30 + 13 × 12 / 2 = **468 unordered pairs**.

A schedule works if and only if every required pair has a common list on which **both** positions were asked and their correct answers differ. One direction is immediate. For the other, let i be live and suppose the pair i,j was missed. Start with thirteen distinct live marks and a common outside mark. Assign j the mark of i. This stamp fits all the answers the schedule observed, even if every outside position was sampled differently. But the list passing only at i will break it. The faulty stamp fits within the fourteen-mark optimum from the previous study.

## Why fewer than 92 cannot work

Take all n tests, with any pattern of paid cells. Each cut gives a string of 0, 1 and blanks of length n. A cut sampled t times has exactly 2^(n−t) possible binary completions. When a pair has opposite paid answers at one common coordinate, the corresponding sets of completions are disjoint.

Take the 13 live columns and **one** outside column with k calls. Write L for the total number of paid live cells, and tᵢ for the counts on those individual columns. Divide the disjoint completion count by 2^n.

~~~text
sum of 2^(−tᵢ) over live i  +  2^(−k)  ≤  1
~~~

For any nonnegative integer h, each column satisfies h + 1 ≤ tᵢ + 2^(h−tᵢ). If tᵢ is larger than h this follows from the first term. Otherwise it follows from 1 + j ≤ 2^j for j = h − tᵢ. Sum those inequalities and use the packing bound.

~~~text
13(h + 1) + 2^(h−k)  ≤  L + 2^h
~~~

The [formal calculation](Columns.terms) uses natural numbers throughout, multiplying through by the volume of the binary cube. It can discard the extra positive term when needed.

- With h = 4, dropping the extra term gives L ≥ 49.
- With h = 5, if any outside column costs at most 2 then L ≥ 54.
- With h = 5, if any outside column costs only 1 then L ≥ 62.

Every outside position needs at least one call. If L ≥ 62 the total is at least 62 + 30 = 92. If 54 ≤ L < 62 each outside column needs two calls, giving at least 114. If L < 54 each outside column needs three, giving at least 139.

## Why seven lists cost more

The live positions and the failing positions immediately outside them require 14 changes as the divider moves. A single passing interval supplies at most two. With seven lists, each of the 14 changes needs its own unique beginning or ending.

If one outside cut costs a single call, every live cut must be asked on that same list with answer 1. Its interval therefore occupies the entire live band. Its two transitions use both outside boundaries. The first and last live cuts must also differ on another list. That other list passes at exactly one end of the band, so it has a transition at a boundary already used. There would have to be at least 15 transitions among seven lists. The [edges proof](Edges.terms) exhibits the extra transition explicitly.

Consequently all 30 outside positions need at least two calls with seven lists. The arithmetic above now forces a total of at least 114.

## How to attain both prices

The first two columns of each plan in [Frontier.terms](Frontier.terms) are inclusive endpoints of its passing interval. The remaining four give two inclusive ranges of paid column labels. Label 0 represents every outside cut, charged separately. Labels 1 through 13 correspond to cuts 15 through 27. The interval 1 through 0 contributes no calls.

| Lists | Calls per outside cut | Distribution of live calls | Rows needed to build each list |
|---|---:|---|---:|
| 7 | 2 | 11 positions with four and 2 with five | 42 |
| 8 | 1 | 3 positions with four and 10 with five | 42 |

The layouts came from a binary tree of decisions. Put the outside case first, followed by the live cuts in order. Separate a contiguous block into two child blocks. If two splits operate on disjoint blocks, one passing interval can cover the right part of the first block and the left part of the second. Leave any intervening positions unasked. Pairing splits like this packs several decisions into fewer lists. The proof checks the actual layouts directly.

For a target interval [p,q], place p−15 blanks, then the full fifteen-row tray, then q−p blanks, the tray again and 27−q blanks. The result is an ordered 42-row list. The software recomputes its actual passing interval. The proofs establish realizability via the [earlier construction](../where-to-cut/Interval.lean).

## A different observation

If you can read the mark, compare it directly with the position distinctions. Each cut must be observed once. Omit one live cut and it could have been assigned the mark of an outside position. Omit one outside cut and it could have been assigned a live mark. All other readings stay the same. This explains the 43-reading bound. It holds under a stable position-only promise. See the [changing-mark simulation](../where-to-cut/trace.html) for a case outside that promise.

## Unresolved

A call can have a different price at a cold start, after a reset, or after changing the divider. If two cuts cannot be tested on the same list without changing its state, what independent record would justify treating the two answers as comparable?
