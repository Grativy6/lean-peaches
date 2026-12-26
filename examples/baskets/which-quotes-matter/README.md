# Which quotes matter?

Christopher D. Pang with Hearthline · PEAR workshop · 26 December 2026

[Try the working copy](index.html) · [Visible data](visible.tsv) · [Proof map](MAP.md) · [Make a local receipt](certify.py)

## Human notes

A team is building a working copy for repeated price comparisons. The reviewer may check any subset of items. Some lines are withheld today and may be available later. Can we keep fewer quote columns and still answer **“Does any supplied quote match this view?”** exactly?

In the example you can need two, three or four quotes. The invoice and all the visible prices stay fixed.

| Assumption about hidden comparisons | One smallest working copy |
| --- | --- |
| Every quote follows the same rule | A and B, or D and B |
| D may differ from the other three | A, B and D |
| All four can vary independently | A, B, C and D |

This is a statement about yes-or-no answers. Keep the original approval record, supplier identities, signatures, prices and revisions. Nothing in this exercise authorizes deletion, payment or replacing one offer with another.

## Catch the change

In the opening example the invoice lists 450 for plate and 320 for welding. A says 460 and 320. D says 480 and 320. Their **match patterns** are identical.

The proposed review copy keeps A and B. Select **Last separate**. Consider a future review showing welding and one hypothetical line that matches only D’s group. D works. A fails on the additional line. B fails on welding. A yes has turned into a no.

Select **All shared** with the same choice of A and B. The distinguishing example is no longer allowed. A covers D. Add D to the working copy and remove A. The answer is still protected. Leave both out and it fails again. Individual removal tests cannot simply be combined.

## The exact criterion

Every original must have a retained replacement satisfying both conditions.

1. The two belong to the same group.
2. On every visible item where the original matches, the replacement also matches.

A group means that each withheld item has a common binary comparison flag across the members of that group. Different items can have different flags. Patterns can vary arbitrarily between groups. There must be at least one withheld item. These are assumptions to justify, never conclusions inferred from the visible prices.

**Why this suffices.** If a quote matches the selected items, its replacement matches the selected visible items by condition 2 and the selected hidden items by condition 1. The retained list is a subset of the original, so a match cannot be invented.

**Why it is necessary.** For any original without a replacement, take every visible item it matches. Add one hidden item on which exactly its group matches. Any retained quote in another group fails on this added item. Any retained quote in its group fails at least one of the selected visible items. The original still succeeds. The test can be performed with one hypothetical hidden item regardless of how many others are unavailable.

The counterexample is constructed from a possible completion. It makes no assertion about an actual withheld amount. If a group rule is unestablished, keep the uncertain quotes in separate groups or compare both possibilities explicitly.

## Why the smallest copy is provably smallest

A working copy is minimum exactly when it satisfies the coverage criterion and no retained member can replace another distinct retained member.

If there is redundancy, remove one and pass its assignments through the other. If there is none, take any competing working copy. For each retained quote A, find a replacement B there, then a replacement for B back in the first copy. This last replacement also covers A, so it must be A itself. Thus B and A have the same group and visible agreement pattern. Two distinct members of the first copy cannot both depend on the same B. The [label-capacity result](common/RunNames.terms) makes that a size bound.

The cheapest size is independent of the precise positive count of withheld items. The rule additionally preserves every numerical minimum conflict size in each admitted completion. It does not preserve which supplier witnesses a match.

## Use a pre-redacted table

Open the viewer and use **Review visible rows** or the [local replay tools](MAP.md). Omit private lines entirely before pasting or loading a file. The visible TSV has headers Line and Invoice followed by one column per quote. Use aligned terms, consistent units and exact amounts. The viewer starts a new table with separate groups.

The following requests keep the visible file and proposed A-and-B copy fixed. They change only the assumed groups.

~~~sh
python3 -B certify.py --visible-tsv visible.tsv --groups 1,1,1,2 --keep 1,2 --compare examples/demo
python3 -B certify.py --visible-tsv visible.tsv --groups 1,1,1,1 --keep 1,2 --save shared-review
~~~

The saved proof includes the visible comparison pattern and group assignment. These may be sensitive. The command reads the source and writes a separate receipt. It does not edit the price sheet.

## Unresolved

This test deliberately requires correctness for any view of any size. If the reviewer may never see more than a few items together, which smaller copies work within that narrower promise?
