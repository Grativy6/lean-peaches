# The order is gone

[Explore the endings](index.html) · [Fictional invoice](visible.tsv) · [Sample receipt](examples/demo/review.json) · [Proof map](MAP.md)

## Human notes

Christopher D. Pang with Hearthline · PEAR workshop · 26 December 2026. A buyer still has the original comparison table and the final working list. The order of omissions is missing. How much of that history can the buyer recover?

## Try the case

Each review tests one quote for removal. Try each quote exactly once. Keep a quote if omitting it would erase the last match on any allowed test. A match means that one quote agrees with the bill on the entire selection of items. The empty selection is also a test.

In the starting exercise, inspect at most one item at a time. A matches plate, B matches cut and C matches both finish and delivery. D matches plate and cut. E matches plate and delivery.

| Requested ending | Compatible orders | What could have been tested first? |
| --- | ---: | --- |
| A, B, C | 25 | C in 5 orders, D in 12, E in 8 |
| C, D | 70 | A in 16, B in 24, C in 14, E in 16 |
| B, C, E | 25 | A in 8, C in 5, D in 12 |

Those three endings account for all 120 orders. Select the bars to explore different first decisions. Raise the cap to two and the first ending becomes impossible because plate and cut together need D.

## Four states for 25 histories

Suppose the ending is A, B, C. Each row below starts with the indicated omissions gone and every remaining quote waiting for a turn. Count as removable any quote that could go now, even a final survivor whose turn must come later.

| Gone | Still removable | Calculation | Count |
| --- | --- | --- | ---: |
| D and E | None | All three survivors can be tested in any order. | 3! = 6 |
| D | A, E | 4 × 6 / 2 | 12 |
| E | A, B, D | 4 × 6 / 3 | 8 |
| None | A, B, D, E | 5 × (12 + 8) / 4 | 25 |

Both routes use the same six completions after D and E have gone. The software computes that state once.

**First decision and first omission differ.** Only 12 orders start with D, yet 15 omit D before E. Three start by keeping C and then omit D. The other two orders starting with C omit E first. The first-omission totals are 15 and 10.

## Why the shortcut works

First check that every original yes has a surviving match. Without this guard, even a one-quote file could return a false positive. The algorithm might assign the one permutation of a protected quote to an empty ending. The empty test already rules that ending out.

Let q be the number of pending decisions, B the number of quotes currently removable, and F the number of compatible complete schedules from this state. Every pending omission is safe because the final list still covers every yes. A survivor can be tested now only if it already has a sole match.

Once a survivor has such a test, it cannot lose it. Put its decision at the front of a valid schedule. That quote stays in the list, so moving its turn anywhere among the q positions gives q valid schedules with the same other decisions. Conversely deleting its turn recovers the shorter order.

Each of the q−B forced survivors can therefore start exactly F/q schedules. First decisions partition the schedules. For B positive we get

**B × F = q × sum of the counts after each possible next omission.**

When B is zero, every pending decision is forced and all q! schedules work. Each child removes one more member of the prescribed omissions. With d omissions, at most 2^d states are needed for this recurrence. The executable stores those states. The proof also identifies every successful path with exactly one schedule number.

## One label changed

The order D, C, E, A, B had ID 11 in the earlier exercise that fixed D before E and used insertion slots. Here it is ID **9** in the lexicographically sorted set for A, B, C. Both the allowed histories and the numbering convention matter. A bare number loses that information.

From the extracted folder, run the [local proof tools](MAP.md) on the original visible bytes.

~~~sh
python3 -B certify.py --tsv visible.tsv --cap 1 --keep 1,2,3 --pick 9 --compare examples/demo
python3 -B certify.py --tsv visible.tsv --cap 1 --keep 3,4 --pick 9 --save another-ending
~~~

No earlier log is supplied. The terms prove which histories could produce the specified outcome. The customer must establish the accuracy of the sheet, the rule, the identity of each column and which procedure was actually followed.

## Unresolved

The first-choice counts already rule out some beginnings. Can a reviewer say exactly which pairs of decisions must be in a particular order in **every** compatible history? Would a list of those necessary precedences be enough to reconstruct all compatible orders?
