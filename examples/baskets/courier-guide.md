# The courier

Christopher D. Pang with Hearthline · Branchline Systems · Offline field guide 05 · 26 December 2026

Extract the full folder. Open [courier.html](courier.html). Step through the three pairs of dates. Choose **All three**, then switch to **Test rival R1 as the reference** and look at dates 1 and 2. [Print the exercise](courier-review.html) to try it with a colleague.

## Human notes

This is a fictional review of a rule for sharing service credits. Each receipt contributes one credit. The office seals the actual grants. The courier can still see the labels on the rows the office sends. Every example fixes what the courier observes and which other histories are admitted.

| Ask | Inspect |
| --- | --- |
| [What can the courier infer?](the-odd-receipt/index.html) | [Argument](the-odd-receipt/README.md) · [Proof map](the-odd-receipt/MAP.md) |
| [What changes after a second delivery?](repeat-business/index.html) | [Argument](repeat-business/README.md) · [Proof map](repeat-business/MAP.md) |
| [Which comparisons cover the rule?](two-dates-at-a-time/index.html) | [Argument](two-dates-at-a-time/README.md) · [Proof map](two-dates-at-a-time/MAP.md) |
| [Did the same history work every time?](the-date-you-skipped/index.html) | [Argument](the-date-you-skipped/README.md) · [Proof map](the-date-you-skipped/MAP.md) |

## Three checks of one case

The [calendar](courier-receipts/dates/schedule.json) tests whether the comparisons would suffice across every admitted history. The [original case](courier-receipts/reference/panel.json) names three different witnesses. The [rival case](courier-receipts/other/panel.json) catches an uncovered date when R1 itself is reviewed. They are separate proof receipts. The two input lists contain the same four records in a different order.

For a light source check, run `python3 -B verify.py --only contract` in each study folder. With the full [tools](two-dates-at-a-time/MAP.md) installed, run the following from this extracted guide folder. Enter your own intended request separately when checking a saved result.

~~~sh
python3 -B two-dates-at-a-time/certify.py "3 1-2 1-3 2-3" --compare courier-receipts/dates
python3 -B the-date-you-skipped/certify.py "5 1:111 2:100 2:010 2:001" --compare courier-receipts/reference
python3 -B the-date-you-skipped/certify.py "5 2:100 1:111 2:010 2:001" --compare courier-receipts/other
~~~

The [machine-readable catalog](courier.json) distinguishes 52 qualified law statements across four study modules. Two modules can legitimately use the same short name. For example, Partner.PriceLaw counts saved rows, while Calendar.PriceLaw counts comparisons.

## Unresolved

These demonstrations cover declared histories, fixed identity and label-only observations. No source list can establish its own completeness. A real review must also justify the choice of scope and who can see the records. The proof receipts include all submitted example records in full.
