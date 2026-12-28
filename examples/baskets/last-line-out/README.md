# Last line out

[Try the checklist](index.html) · [One-page example](example.pdf) · [Inspect the proofs](MAP.md)

A buyer runs two proposed changes together and gets exactly the number of new passes predicted by the single tests. The same happens for every pair. **Can the full rollout still admit orders that none of those tests saw?**

Yes. The three lines on the [sample sheet](triangle.tsv) each require at least one of two rivals to appear before the broad quote ★.

| Line | Earlier rival required |
| --- | --- |
| 1 | A or B |
| 2 | A or C |
| 3 | B or C |

There are 24 orders of the four quotes. Half pass the original checklist. Removing any one line adds two passes.

| Lines removed | Predicted passes | Actual passes | Unexplained by single changes |
| --- | ---: | ---: | ---: |
| None | 12 | 12 | 0 |
| Any one | 14 | 14 | 0 |
| Any two | 16 | 16 | 0 |
| All three | 18 | 24 | **6** |

Those last six are exactly the orders with ★ first. Every one of them fails all three lines. Keeping even one line blocks them all.

## Follow one order

Open **Triangle**. Choose **Try a pair**. ★ → C → B → A is still blocked. Remove line 3 as well, and that same order goes through. Move C forward by one place. Only line 1 fails now. Moving B ahead of ★ too restores a pass on the original checklist. Tap any of the 24 colored orders to see what it failed.

Try **Blue** and **Gold**. Each started at 348 passes in 720 orders. In Blue, deleting every line hides 240 passes beyond the single tests. In Gold, it hides 276. Pick any proposed group in the lower panel to isolate the first interaction. “First” means no proper subset creates an extra pass. There can be several such groups.

## A better way to test pairs

Keep the **full proposed deletion** in force. Choose two removed lines. Put all their names after ★ and every other rival before ★. Mark every original line that fails this order.

- If a kept line fails, these two cannot jointly cause a new pass. Moving even more rivals after ★ can only leave more lines unsatisfied.
- Otherwise you have found a new pass that required several deletions. Save its list of failed lines.

Do this once per pair. Collapse duplicate lists. Discard any list that contains a strictly smaller one. Every surviving list is a first interaction. **Any rollout inside this proposal has an extra pass exactly when it contains one of those lists.** This identifies where the arithmetic can break. A separate weighted count tells you by how much.

The triangle needs just three pair trials. For 17 lines there are 136 pair trials, compared with 131,072 subsets including the empty one. The proof also covers repeated, empty and redundant lines.

## How long can it hide?

Suppose there are k lines in total and every one is indispensable. A surprise can first appear when all k go exactly when there are at least k rivals and k is at least two. To see the limit, look at the names occurring anywhere in the lines. Every two lines must cover all these names. Each line must leave out some name, or another line would make it redundant. No two lines can leave out the same name.

For the construction, number the lines and rivals together. Each line allows everyone except the rival with its number. Failing two distinct lines puts everyone after ★. The extra passes are exactly the orders with ★ first. With 17 lines and 17 rivals the 17 single tests account for 355,687,428,096,000 new passes and the last change reveals **another 355,687,428,096,000**. The slider uses the factorial formula. No enumeration of 18! orders is needed.

**Three copies** shows what the condition buys. One rival and three identical lines can hide an interaction until all three copies are gone.

## Recheck the example

Use a local copy of the kit with the [listed tools](MAP.md#local-replay). The first command regenerates the proof files from the input and compares them byte for byte with the saved example. It checks only newly generated proof files. Supply your own copy of the original input.

~~~sh
python3 -B certify.py --tsv triangle.tsv --order 1,4,3,2 --compare examples/demo
python3 -B certify.py --tsv blue.tsv --order 5,1,2,3,4,6 --save blue-result
python3 -B certify.py --case "impact 3 3 3 5 6" --order 1,4,3,2
~~~

[Triangle receipt](examples/demo/review.json) · [Lean](examples/demo/Invoice.lean) · [Rocq](examples/demo/Invoice.v) · [Blue](blue.tsv) · [Gold](gold.tsv)

For the sheet path use UTF-8 tab-separated text with up to eight labeled rows and five rivals. The first columns are **Rule** and **Remove**. A 1 marks a line to delete. Each remaining column marks membership of a rival in that rule. A row with no names always fails. With no rows every order passes. The reader uses local labels A through E and keeps a key for imports. Applying a different batch on screen changes the replay command. To bind a sheet to the changed decision, update its Remove column first.

For a direct command, the first number counts rival names. The next is the mask of removed lines. Each remaining number represents one rule. The first bit stands for the first row or rival column, respectively. In an order, ★ is 1 and rivals start at 2. Inside proofs, positions start at zero.

The page runs offline. Its JavaScript calculation is separate from the paired replay. The proofs start at masks. The choice of policy, completeness and accuracy of the checklist, review frequency and business consequences need independent judgment.

## Unresolved

Suppose the checklist consists exactly of the minimal groups hitting all sets of price matches. Must a first interaction on k rules require at least k(k−1)/2 matching rows, even with additional rivals and other rules kept in force?
