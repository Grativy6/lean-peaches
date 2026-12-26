# Which quote matched?

Christopher D. Pang with Hearthline · PEAR workshop · 26 December 2026

[Review an invoice](index.html) · [Sample TSV](example.tsv) · [Proof map](MAP.md) · [Check a local sheet](certify.py)

## Human notes

A fabricator submits one invoice. Purchasing has three quotes on file. Each pair of invoice lines agrees with at least one quote. Can someone show the single quote that covers the bill?

**In this example there is none.** The reviewer has to compare three lines together before the problem appears.

| Item | Invoice | Quote A | Quote B | Quote C |
| --- | ---: | ---: | ---: | ---: |
| Cut plate | 450 | **460** | 450 | 450 |
| Weld frame | 320 | 320 | **300** | 320 |
| Finish | 140 | 140 | 140 | **160** |
| Delivery | 90 | 90 | 90 | 90 |

Open the viewer. Click **Next pair** through all six choices. One or more quotes always survive. Click **Smallest conflict**. The plate eliminates A, the frame eliminates B, and the finish eliminates C. Delivery contributes nothing to that conflict. Click any of the three removal buttons to see which quote comes back.

A useful way to return the finding is “None of the three supplied quotes matches these three amounts together. Is there a revision or an approved combination that covers them?” The calculation leaves that decision with the people who made the agreement.

## Bring a table

Use **Review a table** to paste tab-separated values or open a local UTF-8 TSV. The browser works offline. Use one row per aligned item and one column per quote. The first two headers are **Line** and **Invoice**. See the [sample](example.tsv). The viewer accepts 1–17 rows and 1–64 quotes. Amounts are nonnegative, with at most nine whole digits and two decimal places. Use a period as the decimal point. An empty amount stops the review.

Agree on item identity, units, currency, taxes, quantities, rounding and applicable versions first. Use prices that already reflect those choices. If mixing quotes or using a later amendment is allowed, the candidate list must reflect that rule. Do not turn missing terms into zeroes. The tool tests exact amounts in the supplied table. Neither a match nor a conflict authorizes payment.

## The exact general rule

Let t be the number of aligned lines, m the number of candidate quotes and k the largest number of lines the reviewer can see together. The reviewer can choose **any** subset of at most k lines. Each view may be supported by a different quote from the same fixed list.

**Passing all such views forces a single complete match for every possible table exactly when k ≥ min(t,m).** Below that limit a misleading table exists. This is a threshold on the amount visible together, not on how many sessions must be held.

- If all lines fit in one view, ask for the full invoice.
- Otherwise, if no quote matches the invoice, select one disagreement per quote. Those at most m lines already rule out every quote.
- If both t and m exceed k, take k+1 distinct lines. Give each of the first k+1 quotes exactly one different disagreement. Any k lines miss at least one of these defects. Extra quotes may repeat a defect and extra lines can agree everywhere.

The logic uses only a grid of matches and mismatches. It applies equally to one run and a fixed list of rival histories. The previous shipping example had an independent reason to restrict which grids are physically possible. Here any grid can be realized by using two different item prices.

## Two sharp boundaries

Suppose all tests up to k lines pass while the whole invoice fails.

**Exactly k+1 quotes.** Each quote has at least one mismatch. No two can disagree on the same line. Otherwise one line catches two quotes and one more line per remaining quote catches them all in k lines. Conversely, pairwise disjoint nonempty mismatch sets suffice. A line can then eliminate at most one quote.

**Exactly k+1 lines.** Each line must have a quote that misses it and agrees everywhere else. Hide that line and ask which quote serves as its witness. Such quotes suffice if no quote matches the whole invoice.

When both boundaries coincide, the mismatch grid is a permutation matrix. For four lines and four quotes there are exactly 4! = 24 such labeled grids. The formal result is the characterization. The factorial count follows by assigning the unique misplaced line of each quote without reuse. The exhaustive census also found 24.

The empty cases matter. With no quotes even the empty selection has no supporting quote. With no lines any available quote matches. A reviewer allowed zero lines learns only whether the supplied list is nonempty.

## Two claims a reviewer should keep apart

Consider an invoice with three lines. Quote A misses 1 and 2. Quote B misses 1 and 3.

Lines **2 and 3** are enough to reject both. Removing either brings a quote back. Yet **line 1 alone** also rejects both. Both proof systems accept the longer conflict as irreducible. We deliberately kept it beside the smaller result.

The generated proofs establish a full match or a conflict and the necessity of each line within that chosen conflict. Rust and Python independently search the bounded table for the minimum and the number of ties. The minimum of an arbitrary instance is a separate computational claim in this kit.

## Unresolved

Can a reviewer verify that a proposed conflict is shortest without trusting the program that searched for it? In particular, can both proof systems reject the longer example when the requested claim is minimum size?
