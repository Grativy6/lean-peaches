# The book too big to print

[Try the review](index.html) · [Proof map](MAP.md) · [Seven-quote sheet](visible.tsv) · [Sample receipt](examples/demo/review.json)

## Human notes

**Can a buyer check a review without first producing the entire rule book?** Yes, for this procedure. The buyer can take one line, see exactly which quotes it names, and make just that line fail. They can also inspect an order and ask for the first, last or any other broken line directly.

Christopher D. Pang and Hearthline · Branchline workshop · 26 December 2026. Fictional prices. The buyer chooses which items count, the comparison units, the maximum selection size and the procedure. Source completeness and historical conduct require separate evidence.

## Two minutes at the desk

The buyer has a quote covering the whole bill. Can it be the sole survivor? Visit each quote once, in order. Try to drop it. Keep it if removing it would lose the last match for some permitted selection of items. One remaining quote must cover the whole selection. Count the empty selection too.

On the small sheet we check one item at a time. Quote 1 matches everything and there are two rivals each for plate, cut and finish. Six other positions compete with it. A pair of specialists can match the same item even when their other prices differ.

1. Leave **Cut I** highlighted. Its review happens before quote 1. Plate has two rivals waiting, cut has one, and finish has two. There are **2 × 1 × 2 = 4** broken rules.
2. Check the two numbers on the ticket. The full book uses IDs 0 through 7. The broken rules have full IDs 2, 3, 6 and 7. In their own list they are numbered 0, 1, 2 and 3. The illustrated line is **6 in the book and 2 among the misses**.
3. Choose **Break only this rule**. The new order is 2, 3, 7, 1, 4, 5, 6. Line 6 alone fails. It has kept its full ID, and now its position in the shorter list is 0.
4. Choose **Undo**, then **One whole group**. Both plate quotes are tested first. Now only the broad quote can cover plate when it comes up. The broad quote stays. All the other quotes can go.
5. Choose **17 items · 273 quotes** and then **One per group**. After testing 136 specialists, one for every pair, a single rule still fails. **One whole group** clears the review with two specialists before the broad quote. Every position still gets its turn in both schedules.

The last example has **87,112,285,931,760,246,646,623,899,502,532,662,132,736** indispensable lines. Try opening the last one. Its ID is one less.

## How a compact question earns that many lines

Let t be the number of visible items and k the largest permitted selection size. List the n = choose(t, min(t, k)) full-size selections. A specialist agrees with the bill on exactly one such selection and all its subsets. Call the specialists assigned to that selection a block. There may be any number of specialists per block, including zero. The broad quote covers all items.

Before the broad quote comes up, every specialist tried so far can go because the broad quote still covers everything. At that turn the broad quote survives **if and only if some block has no rival left**. If every block still has a rival, every smaller selection has one too, by extension to a full-size selection. If a block has no rival left, the broad quote is the only remaining match for its full selection. Once it stays, every later specialist can go.

Write a flat checklist with one kind of line. A line names a group of specialists and requires at least one of those positions to come before the broad quote. All lines must pass.

- To be required, a line must meet every block. Otherwise put the entire missed block first and every named specialist after the broad quote. The review works and this line fails.
- To be indispensable, a line must name exactly one member per block. A second member of the same block can be removed while leaving a required line. To isolate a minimal line, put all unchosen positions first, the broad quote next and all its chosen members last. Every other minimal line names somebody who already went.
- Hence the full checklist has **the product of the block sizes** in indispensable lines. To count just the broken lines, replace each block by its still-waiting members and multiply again. That list is empty precisely when the review works.
- A missing block makes both products zero. At cap zero there is one block for the empty test. A sole broad quote succeeds immediately.

This is a lower bound on explicit lists in that rule language. The block test represents the same decision compactly. It can stop looking for a reason as soon as it finds a clear block. Nothing in the count calls for storing the full list.

For two specialists per block, each line is one binary choice per block. With 17 items inspected in pairs there are 136 blocks. The **minimum list length is 2^136**, and an ID from 0 to 2^136−1 fits in 136 bits. The count itself needs one more binary digit. The two are easy to confuse.

## Carry the receipt

For a sheet in the small format, start with the [replay environment](MAP.md). The first command regenerates the sample from your price sheet. The second uses only the block map. The third saves the cleared case.

~~~sh
python3 -B certify.py --tsv visible.tsv --cap 1 --order 3,1,2,4,5,6,7 --pick 2 --compare examples/demo
python3 -B certify.py --case "review 3 1 1,2,3,1,2,3 3,1,2,4,5,6,7" --pick 2
python3 -B certify.py --tsv visible.tsv --cap 1 --order 2,5,1,3,4,6,7 --save cleared
~~~

When asking about a violation, `--pick` means the **zero-based index among violations**. The first one is included automatically. The order and quote positions start at one. Reproduce the handoff from a copy of the source you chose. A change to a price can preserve every match while changing the sheet binding.

The larger example uses standalone Rust and the offline browser. The exact law for its list size is formal in both languages. Only small submitted reviews get generated, individually checked Lean and Rocq receipts from this tool.

## Unresolved

What if a specialist can compete for more than one selection? When does multiplying the block sizes still give the right number of indispensable lines, and how can we exhibit an overcount?
