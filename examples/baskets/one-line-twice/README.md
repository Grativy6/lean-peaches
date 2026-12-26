# One line twice

[Try the checklist](index.html) · [One-page review](example.pdf) · [Paired proof map](MAP.md) · [Sample receipt](examples/demo/review.json)

## Human notes

**Am I paying for different checks, or for the same rule written several ways?** On the Blue sheet there are 36 ways to choose a rival from every row. Only four distinct rules earn a place on the checklist. You can inspect every step that separates those numbers.

Christopher D. Pang with Hearthline · 26 December 2026 · Local Branchline workshop. The sheets here are fictional. Quote positions stay distinct even when prices agree. Nobody’s actual conduct or award is determined by the counts.

## Try the two buttons

The buyer visits each quote once. Drop it unless that would lose the last match for some permitted selection of items. A single quote must match every price in a selection. The broad quote ★ covers everything. We want to know when it finishes alone.

For each full-size selection, write down all its rivals. Here the cap is one item, so each row is one item. Choose one name per row. That gives a rule requiring at least one of those names to come before ★.

| [Blue](blue.tsv) | Rivals | Choice 27 | Choice 29 |
| --- | --- | --- | --- |
| Plate | A B E | E | E |
| Cut | C D | C | C |
| Finish | B C E | C | E |
| Delivery | D E | E | E |

Click **ID 27** and **ID 29**. Only finish changes. Both choices say **C or E before ★**. Both C and E earn their places. Plate needs E from this group. Cut needs C. Finish can take either. Delivery needs E. So exactly 1 × 1 × 2 × 1 = 2 choices produce that rule.

Choose **Extra names**. This time at least one name can go away and the remaining group still meets every row. The example reduction shown is just one possibility. A different removal order may lead to another minimal group.

| Sheet | One choice per row | Distinct indispensable rules | Further copies of those rules | Choices with a removable name |
| --- | ---: | ---: | ---: | ---: |
| [Blue](blue.tsv) | 36 | 4 | 3 | 29 |
| [Gold](gold.tsv) | 36 | 5 | 5 | 26 |

The last three columns add to the first number on each sheet. We charge a repeated nonminimal choice only to the last column. The ID 29 in the first example and the total 29 in the last column are different facts. Selection 29 is one of the repeats.

## When multiplication is exact

For any finite family of rival lists, take the product of the list sizes. That always counts the ordered choices and always bounds the number of distinct indispensable rules.

**The product overcounts exactly when all lists are nonempty and two rows share a name for which at least one row has an alternative.**

- **Separate rivals.** No sharing is possible. Every choice gives a different indispensable rule.
- **Only A twice.** Both rows force A. The product is one, and the only rule is A. Use **Edit matches** and add B to the first row only. The product becomes two while the rule count stays one.
- **Empty row.** No choice can fill every row. Both counts are zero. In the quote model, ★ already has a test it alone can cover.

After removing repeated rows and any row that contains another, the product on that reduced input is exact precisely when the remaining rows are pairwise disjoint. Reducing the rows can change the product. Keep the original table if you need to explain its overcount.

## The two-ID proof

A group is required if it intersects every row. Otherwise all the rivals of a missed row could go before ★ and the whole proposed group could follow. This would be a successful order violating the proposed rule. A required group is indispensable when it has no smaller required subset.

Suppose two rows share X and one can also take Y. Keep X in the other row. Hold every unrelated choice fixed. Compare the choice using Y with the choice using X in the flexible row.

1. If Y already occurs elsewhere, both produce the same set.
2. Otherwise switching to X strictly shrinks the set. The original group was not minimal.

Either way the first ID can be skipped. The proof gives a complete listing with one fewer position. The converse also holds. Whenever any savings are possible, there exist two different IDs whose name sets are equal or one contains the other.

For a particular indispensable group, restrict each rival list to the names in that group and multiply again. Every choice inside the group must use all its names, since a proper subset cannot meet all the rows. This gives the exact number of occurrences and a way to look up any one of them.

## Carry the result

Use the [local replay tools](MAP.md) from this folder. The first request checks the saved Blue case. The second saves a different selection. The third checks only the input masks.

~~~sh
python3 -B certify.py --tsv blue.tsv --cap 1 --id 29 --compare examples/demo
python3 -B certify.py --tsv blue.tsv --cap 1 --id 27 --save other-copy
python3 -B certify.py --case "audit 5 19 12 22 24" --id 29
~~~

The proof starts at the masks. The TSV route additionally records a digest of the exact input and the cap. Check row order and supplier identity yourself. A direct request does not carry the source file. The browser and the standalone reader calculate locally. Running the paired command regenerates formal sources, replays them and compares the receipt when requested.

## Unresolved

Two rules can contain the same number of names. Does dropping either one admit the same number of bad orders? How many good orders does deleting just one name exclude instead?
