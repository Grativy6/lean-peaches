# Which quote?

Christopher D. Pang with Hearthline · Branchline Systems · Offline field guide 06 · 26 December 2026

Extract the whole kit and open [invoice.html](invoice.html). Try **Hide delivery** and **Hide plate**. The second shortened bill leaves a possible match. Both shortened inputs contain the same number of visible lines.

## Human notes

[Print the five-minute review](invoice-review.html) to try the exercise with another person. All records are fictional. This complete demonstration includes the full sample invoice and both shortened sheets. Never send the whole exercise folder as a way of redacting a real file.

For your own sheet, use the [minimum checker](no-shorter-list/index.html) for a complete bill. For a public subset, first create a separate file with only the permitted rows. Leave out totals and metadata tied to unapproved prices. Then use [the hidden-line profile](how-many-blanks/index.html). A review receipt can itself disclose comparison patterns. Decide who may see those before sharing anything.

| Buyer question | Argument and proof |
| --- | --- |
| [Can every pair agree?](which-quote/index.html) | [Read](which-quote/README.md) · [Verify](which-quote/MAP.md) |
| [Is this the shortest conflict?](no-shorter-list/index.html) | [Read](no-shorter-list/README.md) · [Verify](no-shorter-list/MAP.md) |
| [Can a price stay private?](one-line-withheld/index.html) | [Read](one-line-withheld/README.md) · [Verify](one-line-withheld/MAP.md) |
| [When does the range stop growing?](how-many-blanks/index.html) | [Read](how-many-blanks/README.md) · [Verify](how-many-blanks/MAP.md) |

## What the three receipts establish

- [Full input](invoice-receipts/sheets/full.tsv) · [Full result](invoice-receipts/full/result.json). No supplied quote matches. Three is the smallest number of lines establishing this conflict.
- [Delivery omitted](invoice-receipts/sheets/delivery.tsv) · [Visible result](invoice-receipts/delivery/range.json). Every possible completion conflicts. The minimum on a completed bill could be anywhere from one through three.
- [Plate omitted](invoice-receipts/sheets/plate.tsv) · [Profile](invoice-receipts/plate/profile.json). One quote still fits. A whole match and conflicts needing one to three lines are all possible.

Use the original reviewed source independently. The commands below reproduce the fictional demonstration from this extracted guide folder with the [toolchain](no-shorter-list/MAP.md) installed. Open each MAP for the corresponding definitions and tests. The browser itself never runs Lean or Rocq.

~~~sh
python3 -B no-shorter-list/certify.py --table invoice-receipts/sheets/full.tsv --compare invoice-receipts/full
python3 -B one-line-withheld/certify.py --visible-tsv invoice-receipts/sheets/delivery.tsv --compare invoice-receipts/delivery
python3 -B how-many-blanks/certify.py --visible-tsv invoice-receipts/sheets/plate.tsv --compare invoice-receipts/plate --hidden 1
~~~

For a lightweight check, run `python3 -B verify.py --only contract` inside each study. The [catalog](invoice.json) records the original archives and the studies' own 53 qualified law statements. Receipt creation, program comparison and checking a theorem’s exact meaning are distinct tasks.

## Unresolved

The mathematics assumes aligned item definitions and a fixed supply of complete quotes. It cannot decide whether an amendment applies, whether quotes may be combined, what additional information the reviewer saw or who can authorize a resolution.
