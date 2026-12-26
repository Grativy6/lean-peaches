# The first lost match

[Try the review](index.html) · [Proof and replay map](MAP.md) · [Fictional sheet](visible.tsv) · [Sample receipt](examples/demo/review.json)

## Human notes

Christopher D. Pang with Hearthline · PEAR workshop · 26 December 2026. The question is whether a **working copy** gives the same yes or no as the original on any allowed selection of items. Keep the source records. This exercise uses invented quotes.

## What could a two-line audit miss?

Your invoice lists 450 for plate and 320 for delivery. You have four quotes.

| Quote | Plate | Delivery | Shared hidden comparisons | In the working copy |
| --- | ---: | ---: | ---: | --- |
| A | 460 | 320 | Group 1 | Yes |
| B | 450 | 300 | Group 1 | Yes |
| C | 450 | 320 | Group 2 | Yes |
| D | 450 | 320 | Group 1 | No |

One or more items are withheld. On each such item, all quotes in the same group give the same match flag against the invoice. The amount can differ. The flag can change from one item to another. Between groups the flags are free. The group assignments come from the reviewer.

**Every two-item review gives the same answer with or without D.** If D matches, C can cover both visible items. With plate and a hidden item, B can stand in. With delivery and a hidden item, A can. With just hidden items, either A or B works. Any other original match is still present in the copy.

**Three can break it.** Suppose one hidden item matches only group 1. Together, plate rules out A, delivery rules out B and the hidden comparison rules out C. Only D survives. This proves a possible loss. It does not reveal a single hidden amount.

Try **Two omissions**. Now C is also absent. D takes two visible comparisons to isolate. C takes only one hypothetical hidden comparison. A correct two-line example can still give the wrong minimum.

## Why one extra column suffices

Fix an original quote. For each retained quote put a mark on every visible item where the original matches and that retained quote fails. Add **one** more column. Mark a retained quote there exactly when it belongs to a different group. The shortest list of columns hitting every retained row gives the cost of losing that original. A blank row means the retained quote can always replace it.

1. Take any real loss. One original matched every selected item. Retain the visible items and replace all selected hidden items by the extra column. Each retained quote ruled out by a hidden item must be outside the matching group. The list can only get shorter.
2. Take any hitting list. Drop unhelpful visible items and let the first hidden comparison match just the chosen group if the extra column is needed. The chosen original passes. Each retained quote fails somewhere. In the formal proof, an unhelpful position can instead repeat a line that the original passes.
3. Do this for **every original**. Use the least finite cost. If every original has a standby, every review is protected. The result holds for every positive number of hidden items.

With r retained quotes and t visible items, any possible loss appears by **min(r, t + 1)**. One mark per retained row suffices. So does the entire projected table. Every positive size through this bound occurs in some example. Choose one fewer visible single-item disagreements than the desired size and add retained quotes in a different group matching all visible items. The last test must distinguish the groups. An empty copy of a nonempty list already fails when you inspect zero items.

## Independent handoff

Load a pre-redacted TSV using **Review visible rows**. The new sheet starts with all quotes retained in separate groups. Align the line names, units and currency first. Supply group evidence separately. Click **Show first loss** to see one possible failure. The slider never needs to go beyond the number of visible items plus one.

For a proof-backed handoff, run these commands from this folder with the [tools in the map](MAP.md).

~~~sh
python3 -B certify.py --visible-tsv visible.tsv --groups 1,1,2,1 --keep 1,2,3 --compare examples/demo
python3 -B certify.py --visible-tsv visible.tsv --groups 1,1,2,1 --keep 1,2 --save another-review
~~~

The first command recreates the saved example from the exact visible bytes. The second tests the two-omission trap. Give the receiving party the intended source and group choices independently of the receipt. The reader reconstructs the proofs before compiling them. It never runs incoming proof files. Treat the visible comparison pattern, file digest and labels as potentially sensitive.

## Unresolved

A team only needs reviews of up to two items. If every remaining quote is indispensable for that limit, could a different copy still be smaller?
