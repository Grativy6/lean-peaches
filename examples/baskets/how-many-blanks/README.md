# How many blanks?

Christopher D. Pang with Hearthline · PEAR workshop · 26 December 2026

[Move the slider](index.html) · [Visible example](visible.tsv) · [Proof map](MAP.md) · [Local receipt command](certify.py)

## Human notes

A reviewer has a price sheet with some whole lines withheld. How long could the shortest explanation of a conflict be? Does the reviewer need to know the private prices, or even the number of rows that stayed behind?

**One receipt for the visible sheet can give the answer for every positive number of withheld lines.** There are two visible numbers worth keeping.

- **u** is the fewest visible lines needed to rule out all the quotes that already disagree somewhere visible. If none are ruled out, u is zero.
- **z** counts the quotes that agree on every visible line. Keep the original quote identities, even for matching columns.

With h ≥ 1 hidden lines and at least one supplied quote, a full match is possible exactly when z is positive. If the complete invoice conflicts, the possible sizes of a shortest conflict are precisely

**1 through u + min(h, z).**

Every integer in that range is attainable while keeping every visible comparison fixed. These are possibilities, without odds assigned. The upper limit concerns what the **full record** could require. A reviewer who sees only the visible record cannot use a hidden price to eliminate a quote.

## Try six quotes

The fictional sheet has two visible discrepancies. Plate rules out A. Welding rules out C. Nothing visible rules out B, D, E or F. Both visible lines are needed to account for A and C, so u = 2 and z = 4.

| Hidden lines | Upper limit if the invoice conflicts | Could it match? |
| ---: | ---: | --- |
| 1 | 3 | Yes |
| 2 | 4 | Yes |
| 3 | 5 | Yes |
| 4 | 6 | Yes |
| 17 | 6 | Yes |
| 1,000,000 | 6 | Yes |

Choose **All ruled out**. The surviving count is zero and the visible evidence already settles the conflict. Choose **All still fit**. The visible evidence has cost zero. Only the withheld prices can eliminate those quotes. With **17 quotes**, the upper limit rises one line at a time until it reaches 17.

## Why the formula is exact

**An upper bound.** Take u visible lines that account for the visibly eliminated quotes. If the full invoice conflicts, every remaining quote has at least one hidden mismatch. Show one such mismatch per survivor or show all hidden lines, whichever is shorter. This gives a conflict of size at most u + min(h, z).

**A witness for the limit.** Allow no new disagreements for quotes already ruled out. Give each surviving quote just one hidden mismatch, on a separate line while there is room. If several survivors need to reuse a line, put them on the last assigned line. Every chosen hidden line is then compulsory, and the hidden lines do nothing to reduce the u visible ones. Deleting those forced slots from any competing explanation proves that it still needs the visible minimum.

**Every intermediate size.** Keep this completed sheet. Pick one hidden line and add new disagreements there, one quote at a time. Each step can lower the minimum by at most one. The earlier [one-line result](common/Withheld.terms) proves that this walk reaches every positive size down to one. The public sheet is unchanged throughout.

**Where it stops.** While 1 ≤ h < z, the next hidden line adds exactly one new possible size. Once h ≥ z, adding more hidden lines changes neither the possible minimum sizes nor the existence of a matching completion. With no hidden lines at all, the exact visible result is the only one. With no quotes, a conflict needs zero lines. The viewer and command take at least one quote.

## Make the result travel

Prepare a sheet containing **only** amounts that may be reviewed. Omit the private rows, their labels and any totals or other fields that depend on them. Use tab-separated UTF-8, headers Line and Invoice, then one named column per quote. The example needs no private amount. A header alone represents zero visible rows.

~~~sh
python3 -B certify.py --visible-tsv visible.tsv --compare examples/demo --hidden 2
python3 -B certify.py --visible-tsv visible.tsv --compare examples/demo --hidden 1000000
python3 -B certify.py --visible "2 10 00 01 00" --save new-profile
~~~

The optional count evaluates the formula. It is absent from the stored receipt. The theorem covers every positive count. In flag mode the first number is the visible item count. A 1 marks a mismatch. With no visible items, use a dash for each quote. See the [proof and replay map](MAP.md) for tools.

## Unresolved

This calculation assumes arbitrary binary comparisons on the hidden lines. Known totals, a required common discount, linked items or restrictions on permitted revisions can rule out completions. If two surviving quotes must use the same hidden terms, how many independent disagreements can the missing rows still support?
