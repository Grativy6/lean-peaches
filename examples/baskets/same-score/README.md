# Same score, different orders

[Explore the comparison](index.html) · [One-page example](example.pdf) · [Proof and replay map](MAP.md) · [Sample receipt](examples/demo/review.json)

## Human notes

**The new review approved just as many cases as the old one. Did it keep all the old approvals?** A buyer can test that claim in both directions and point to a specific changed decision. Here “approved” means just one thing. The broad quote finishes alone under the stated procedure.

Christopher D. Pang and Hearthline · 26 December 2026 · Local Branchline workshop. These are fictional quotes and a specific review model. Decide whether that question, that set of offers and those item comparisons describe your work before using the answer.

## Try it in a minute

The buyer tests each quote once for removal. Keep it when dropping it would leave some allowed selection of items without a match. For a selection to match, a single quote must match every price in that selection. Count the empty selection too. The broad quote covers everything. In the first example the buyer checks one item at a time.

Start in **Equal totals**. The two sheets have matching item counts, rival counts per item, items matched by **each** named rival, and all six counts of rivals shared by pairs of items.

| Item | [Blue rivals](blue.tsv) | [Gold rivals](gold.tsv) |
| --- | --- | --- |
| Plate | A B E | B C D |
| Cut | C D | A E |
| Finish | B C E | B C E |
| Delivery | D E | D E |

1. Try **C D ★ A B E**, the opening order. ★ is the broad quote. C and D can both go because ★ is still there. Blue now needs ★ to cover cut. Gold can still cover cut with A or E, and every other item also has a rival. Gold drops ★.
2. Select **Try this order** under Gold → Blue. A and E go first. Now Gold keeps ★ and Blue drops it.
3. Hold ★ in the third slot. Each sheet still accepts 24 orders in that slot. Of those, only 12 are common. Across all six slots, the two acceptance totals tie at every position.
4. Switch to **Equivalent edit**. Item names and row order change. A mapping from item 1 to 2 and 2 to 1 carries every favorable decision in each direction.
5. Switch to **Higher cap**. The offers stay the same. Inspecting two items together now earns one version a reason to keep ★ that it previously lacked. Preservation works only one way.

## Why the switch is easy to miss

There are 720 possible labeled orders. Here is how they divide.

| | Gold keeps ★ | Gold drops ★ | Total |
| --- | ---: | ---: | ---: |
| Blue keeps ★ | 324 | 24 | 348 |
| Blue drops ★ | 24 | 348 | 372 |
| Total | 348 | 372 | 720 |

A report moving both 24s to the diagonal could still show 348 approvals per sheet. Both provers rejected that altered table.

Exactly four sets of preceding rivals change the decision. Internal order within each side of ★ is irrelevant to the verdict.

| Precisely who went before ★ | Whose review keeps it? | Orders |
| --- | --- | ---: |
| C D | Blue | 12 |
| A C D | Blue | 12 |
| A E | Gold | 12 |
| A C E | Gold | 12 |

For m rivals, a *specific* earlier set of size d accounts for **d! × (m−d)!** complete orders. With five rivals both 2! × 3! and 3! × 2! are 12. The changed decisions therefore come in two lots of 24. These counts make no assumption about the relative likelihood of orders.

## The general test

Choose an item cap on each sheet. A full selection uses as many items as the cap permits, up to the number of items. At cap zero the only selection is empty. For each selection, write down every rival matching it. These lists can overlap.

While ★ is waiting, every rival tested so far can be dropped. At its turn ★ is kept precisely when all rivals for at least one full selection have gone. Any shorter test can be extended to a full one, and any rival matching the larger selection matches the smaller test too.

**Blue’s favorable orders all survive on Gold if and only if every Blue selection has a Gold selection whose rival list is contained in the Blue list.** The replacement selection may involve entirely different items. This guarantee concerns sole survival of ★. Whether the items mean the same thing is a separate question.

- If an old list cleared, so did its replacement. This proves preservation for every order.
- If a Blue list lacks such a replacement, test its rivals first, then ★, then the rest. This single order works for Blue and fails for Gold.

Reverse the test for the other direction. Both directions together establish agreement on every labeled order. There is no need to sample orders to decide preservation.

The earlier group checklist also changes. For each group at least one named member must go before ★. The Blue rules are BD, ACD, CE and DE. Gold needs ABD, ACD, BE, CE and DE. The number of ways to choose a rival per item is 3 × 2 × 3 × 2 = 36 in both cases. Each rival can appear on several item lists, so that product overcounts the distinct indispensable rules.

## Check your own pair

Use **Compare my sheets** for a local exploration. Inspect approved inputs only. Every sheet starts with Line, Invoice, the all-matching quote and its rivals in identical column order. The item rows and caps may differ. The buyer is responsible for stable column identity. Keep the source files separate from a received report.

With the tools in [the map](MAP.md), run these commands in this folder.

~~~sh
python3 -B certify.py --sheets blue.tsv gold.tsv --caps 1 1 --order 4,5,1,2,3,6 --compare examples/demo
python3 -B certify.py --sheets blue.tsv gold.tsv --caps 1 1 --order 2,6,1,3,4,5 --save reverse-case
python3 -B certify.py --sheets examples/labels-before.tsv examples/labels-after.tsv --caps 1 1
~~~

The review order uses quote positions from 1. Here 1 is ★, then 2 through 6 are A through E. Omit the order for a comparison covering all orders without a singled-out example. The direct flag command in the viewer reproduces the proof statements. Only the sheet form also binds both input files byte for byte.

The program checks supplied comparisons. An example order demonstrates a possible difference. Verifying an allegation that someone carried out that exact review would require independent evidence of their actions.

## Unresolved

When one rival can cover several selections, the product of their rival counts can overstate the number of indispensable rules. After removing duplicate and redundant selections, is equality exactly the case of disjoint rival lists? Can a buyer locate a specific double count or unnecessary line?
