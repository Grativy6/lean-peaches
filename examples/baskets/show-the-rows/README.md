# Show me the rows

[Try the report](index.html) · [Print one page](example.pdf) · [Proof and replay map](MAP.md)

A reviewer says a rollout changed more decisions than all its individual changes predicted. This first happened when the team removed **all 17** proposed rules together. The buyer has only **135** original matching rows. Could the report follow from this evidence?

**No, under the complete checklist procedure below.** It would take at least 17 distinct rival names and 136 rows of matches. Both bounds can be reached together. Extra rival names cannot make 135 rows suffice.

## Try to fool the count

Open **17 lines**. The bottom-right highlighted cell is PQ. Both names have to occur together, with no other involved name on that row.

1. **Remove row**. There are 135 records, with one required pair missing.
2. Restore the inputs. **Replace with duplicate** leaves 136 records, but PQ still has no evidence.
3. Restore, then **Add a name**. P and Q still occur together. The larger set no longer supplies PQ.
4. Restore and **Add conflicting row**. All 136 pairs are present. The extra record prevents the checklist from arising under this procedure.

Click any marked cell to see its record, or use the selector and arrows. These controls alter a hypothetical copy. The supplied files stay unchanged.

## What exactly was claimed?

For each allowed item comparison, a matching row names the rivals that could cover it instead of the broad quote ★. A checklist line names an inclusion-minimal group of rivals meeting every matching row. “Minimal” means removing even one name would leave some row untouched. The full checklist contains every such group, once each.

Each line requires somebody from that group to be reviewed before ★. An order is newly admitted if it fails the old list and passes after the proposed deletions. A **joint error** is a newly admitted order that none of the single deletions would admit. A **first interaction** means there is a joint error and no strictly smaller batch within the proposal causes one. Other lines in the original checklist stay in force.

## Why the pair count is unavoidable

Look only at names on the selected lines. Any two selected lines must cover all those names together. If they missed a name, there would be an order failing those two, leaving at least one selected line satisfied. That would expose a joint error in a smaller batch. The [proof map](MAP.md) gives the precise argument that no retained line can interfere.

Each selected line must omit a name. Otherwise it would contain another selected line and be redundant. Pick one omitted name per line. No two lines can omit the same one.

Choose two of these names. Remove them from the set of involved rivals. Now no selected line fits inside what remains, so some matching row has lost its last rival there. Within the involved names, this row must consist of exactly the chosen pair. A singleton could not meet the line omitting its one name.

Each pair therefore needs a different record. With k lines, the exact general bound is

**k ≥ 2, at least k rivals, and at least k(k − 1)/2 matching rows.**

To reach it, give each line every name except its own. Supply one row per pair. A group meeting every pair can omit at most one name, so these are precisely the indispensable lines. Failing two of them puts all the names after ★. Every line fails together. With the original set of names and records, the first joint error really can require the whole batch.

The theorem is about the **possibility** of such a checklist at given sizes. To check a particular file, inspect its names and rows.

## What if the other office has more names?

Open [Six rivals](review.tsv). The selected lines are ABCD, ABCE and ADE. The other three indispensable lines BDF, BEF and DEF remain in force. F appears only outside the selected lines. Set F aside for this question.

| What the three lines do | What a matching row must show after setting F aside |
| --- | --- |
| All three include A | A alone |
| One line omits E, another omits D | DE |
| A third line omits B and C | BD, CD, BE and CE |

These particular three lines need **six** distinct comparisons, even though the general floor for three lines is three. The original record CEF counts as CE here. A record containing the entire group of rivals is compatible but supplies none of the six obligations.

In general, put the names omitted by each line into a separate group. Every common name needs its own singleton. Every pair of names from different omitted groups needs its own pair. Every projected row must contain at least one of these singletons or pairs. The two conditions together are necessary and sufficient.

- **Missing** means at least one exact comparison is absent in the supplied records.
- **Conflict** means at least one supplied row fails to meet a selected line. Adding other rows cannot make that particular row meet the line.
- **Both** can happen at once. A compatible report requires all exact comparisons and no conflicting row.

## Recheck two receipts

Use the [listed tools](MAP.md#local-replay). From the extracted kit run

~~~sh
python3 -B certify.py --tsv seventeen.tsv --compare examples/seventeen
python3 -B certify.py --tsv review.tsv --compare examples/demo
python3 -B certify.py --tsv duplicate.tsv --save missing-example
python3 -B certify.py --tsv conflict.tsv --save conflict-example
~~~

[Seventeen-line input](seventeen.tsv) · [136-row record](examples/seventeen/review.json) · [Six-rival record](examples/demo/review.json) · [Same count](duplicate.tsv) · [Conflicting input](conflict.tsv)

Use tab-separated UTF-8 with **Kind**, **ID** and one column per rival. Use unique IDs. Each **Line** lists the names allowed on that proposed rule. Each **Match** gives rival membership for one supplied comparison. Use 1 for present, 0 for absent. Keep every matching row for the scope. The kit accepts up to 17 rival names, 63 proposed lines, 320 match rows and 256 KiB.

The sheet route binds the original bytes. Direct masks start one layer later. An ID alone cannot establish that two records came from independent checks. The reviewer still has to establish authenticity, completeness and whether this is the right rule for the business.

## Unresolved

A file can be missing a required comparison and contain a conflicting record. Under a stated model of correction, how many records would need attention? Can one independently documented correction address both problems?
