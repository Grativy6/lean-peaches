# At the time · Offline field guide 08

[Open the guide](histories-r2.html) · [Print the buyer exercise](history-review-r2.html) · [Read the catalog](histories-r2.json)

## Human notes

Christopher D. Pang with Hearthline · 26 December 2026. This is a fictional purchasing exercise. Keep every original record and decide what constitutes an allowed review before checking an explanation.

### Revision 2

The direct --case command in the final study now checks the current option name. The earlier edition’s sheet commands worked. Both input routes now have regression tests. The six statements and proof files are unchanged. Run `python3 -B log-without-order-r2/check_cli.py` to compare the direct case with the sheet evidence.

## Would you sign it?

“We kept C because only C matched delivery.”

The final file contains A, B and C. Only C matches delivery there. On the supplied order D, C, E, A, B, quote E still matched at C’s turn. C already had a valid reason to stay. Only C matched finish. The proposed ending is right. The offered reason came too late.

Change just the reason. Then change just the order. Ask which version the available evidence actually supports. A compatible schedule is not by itself a historical finding.

## One sheet, six receipts

All six checks use the same [five-quote TSV](log-without-order-r2/visible.tsv). Each quote is tried for removal once. Keep it precisely when an allowed test would lose its last match. The limit here is one item at a time.

| Question | Inspect |
| --- | --- |
| Was the submitted reason valid at C’s turn? | [Late claim](history-receipts/late/review.json) |
| Would finish justify C without changing the order? | [Changed reason](history-receipts/finish/review.json) |
| Would delivery work if E went before C? | [Changed order](history-receipts/wait/review.json) |
| If D goes before E, how many full schedules fit? | [15 schedules, ID 11](how-many-orders/examples/demo/review.json) |
| Why does the reverse log leave 10 schedules? | [The changed intermediate choice](missing-factors/examples/demo/review.json) |
| If the log is lost, how much does the final list tell us? | [25 schedules, ID 9](log-without-order-r2/examples/demo/review.json) |

The same schedule D, C, E, A, B gets ID 11 in the fixed-log indexing and ID 9 in the all-orders indexing. The web page computes a separate bounded fact by inspecting every order. Of the 25 histories, delivery is timely for C in 16 and premature in nine. The three stated cases and count have paired proof receipts. Individual cells outside the three cases are calculations in the viewer.

## Inspect and replay

[Decision time](in-time/MAP.md) · [Fixed log](how-many-orders/MAP.md) · [Adjacent swap](missing-factors/MAP.md) · [Forgotten order](log-without-order-r2/MAP.md)

These four kits contain 67 module-qualified laws. Their individual front pages explore their own examples. The first kit has a smaller starter sheet. The guide uses the five-quote sheet throughout and passes it explicitly to the first kit for the three supplementary cases.

Unpack the archive and open histories-r2.html for offline use. No data leaves the browser. To recheck the six cases, inspect the code and use the tool versions from the maps. From the extracted folder run

~~~sh
sha256sum -c SHA256SUMS.txt
python3 -B replay-histories-r2.py
~~~

The [replay tool](replay-histories-r2.py) reconstructs each request separately and checks the saved proof sources against new ones derived locally. Success includes reproduction of the objection. It does not mean every submitted claim was accepted. The proof systems can share mistaken assumptions. Line alignment, accuracy of the source, eligible questions and evidence of actual time order remain outside these proofs.

## Unresolved

Can all the compulsory before-and-after pairs together rule out every impossible order?
