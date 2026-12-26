# The missing factors

[Compare two logs](index.html) · [Source invoice](visible.tsv) · [Proof map](MAP.md) · [Checked comparison](examples/demo/review.json)

## Human notes

Christopher D. Pang with Hearthline · PEAR workshop · 26 December 2026. A buyer asks what changes when a reviewer interchanges two neighboring omissions. These are hypothetical reviews of a fictional invoice. Keep the original records and supply the scope separately.

## Which decision changed?

One review tests up to one item at a time. Attempt to remove each quote once. Keep it when its removal would lose the last match for some permitted item selection. Include the empty selection. Every undisturbed yes needs just one match.

A, B and C are the requested survivors. D and E are the two omitted quotes. The log records omissions only. A complete schedule includes all five decisions.

| Quote | Items matching the invoice |
| --- | --- |
| A | Plate |
| B | Cut |
| C | Finish and delivery |
| D | Plate and cut |
| E | Plate and delivery |

At the beginning only C has a test to itself. Four quotes are individually removable.

- **D goes first.** Cut now needs B. A and E can each go. Two choices remain.
- **E goes first.** B and D still both match cut. A, B and D can each go. Three choices remain.

There are 120 complete schedules on the five labeled quotes before we specify any ending. Exactly 120 / (4 × 2) = **15** leave A, B and C with D going first among the omissions. The reverse log admits 120 / (4 × 3) = **10**. The other 95 leave different lists.

If you already trust the count for the first log, you can get the count for the other by looking only between the two decisions.

**15 × 2 = 10 × 3.**

Choose **Same count**. Two different sets of removable quotes have the same size. Each log admits eight schedules. A receipt naming only the counts loses the distinction. The sample includes a membership proof for every step in each log.

## Why the numbers fill a factorial

First require that the requested ending preserves all original yes answers and that each survivor has a test only it passes at the end. Otherwise the count is zero. Write b for the number of omitted quotes and n for the number staying.

Process the prescribed omissions alone. For each survivor, record the earliest prefix length where it has a sole match. Call this its wait. Sort the waits h[i] from largest to smallest, starting at index zero.

| Factors | Rule |
| --- | --- |
| Insertion slots for survivor i | W[i] = b + i + 1 − h[i] |
| Removable quotes after q omissions, with q < b | B[q] = b − q + number of survivors still waiting at q |

The slot factors increase strictly. The removable factors decrease strictly. For a survivor still waiting at q, at least i+1 survivors are waiting and **W[i] < B[q]**. For one already eligible, at most i are waiting and **W[i] > B[q]**. There are b+n distinct positive factors, all at most b+n. They use every integer from 1 to b+n exactly once.

The [earlier indexing proof](common/OmissionClock.terms) counts valid complete schedules by multiplying the insertion widths. So this count, multiplied by all removable counts, is **(b+n)!**. A neighboring interchange changes just one intermediate active set. All the other removable factors cancel, even when sorting the survivors changes their internal numbering.

## How large can it get?

With n survivors the larger count is at most **n+1 times** the smaller one after a single neighboring swap. At the changed step at least one omission is pending. If d omissions remain then both removable counts lie between d and d+n. Their ratio cannot exceed n+1.

Every positive n attains the bound. Give each survivor one separate item to match. Add a broad quote matching all items and a blank quote matching none. Use a one-item cap. The broad quote going first among the two omissions gives (n+1)! possible schedules. The blank quote going first gives n!. With seventeen survivors the ratio is eighteen.

## Carry a comparison

Use the [replay tools](MAP.md) inside the extracted folder. Quote positions and the chosen neighboring pair both start at one. The first request binds the exact supplied bytes and compares the sample. The second checks an impossible ending after increasing the cap.

~~~sh
python3 -B certify.py --tsv visible.tsv --cap 1 --omit 4,5 --swap 1 --compare examples/demo
python3 -B certify.py --tsv visible.tsv --cap 2 --omit 4,5 --swap 1 --save pair-check
~~~

The receipt establishes a conditional count, the factor lists, and the column IDs removable at each recorded position for a feasible case. Keep the source and its interpretation in view. A count of possible histories does not say how likely they are or identify the actual one.

## Unresolved

Can we forget the omission order and count the schedules for a final list directly, without adding up every possible log?
