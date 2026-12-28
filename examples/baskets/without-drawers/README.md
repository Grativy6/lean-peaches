# Two envelopes. No names.

[Read the mail](index.html) · [Print a one-page example](example.pdf) · [Reason through the counts](ARGUMENT.md) · [Replay the checks](MAP.md)

A supplier has to choose a manual for a branch office. The lengths of the drawer chains determine the manual. The actual addresses belong to the office. Can a clerk send enough information to choose the manual while leaving the addresses behind?

**Yes, for the complete frequency lists in this exercise.** Even if the two lists arrive in different orders, they determine every length, including how often each occurs. The office still needs its own translation from those lengths to its floor plan.

## Open the mail

[Start with seventeen drawers](index.html). Each slip gives one drawer’s number of appearances. Names have been rubbed off. Two drawers can carry the same number.

| Envelope | What the clerk included | Slips received |
| --- | --- | --- |
| A | Drawers that appear on some but not all smallest cards. Count appearances on those cards. | 2, 2, 4, 4, 4, 4, 6, 6 |
| B | Drawers absent from every smallest card. Count their appearances on cards with one extra blank. | 16, 16, 16, 16, 16, 16 |

1. Add the smallest and largest entries of A. The office has **eight** smallest cards. An empty A would mean one.
2. Divide eight by two. The factor four gives an even chain of 2 × (4 − 1) = **six drawers**. It takes two copies each of 2, 4 and 6. Two 4s remain, giving a chain of length two.
3. Divide sixteen by eight. A factor of two on the odd side gives 2 × 2 − 1 = **three drawers**. It takes a pair of 16s. The six slips pay for three such chains.
4. Multiply the even factors, four times two. They predict eight smallest cards. Both envelopes regenerate exactly. The manual is **2, 3, 3, 3, 6**.

Select the six-drawer chain. **Show another grouping** trades the two 4s it uses. Six ways to choose two of those four displayed slips all give the same manual. The gold marks show one consistent assignment. They have no claim on which original drawer sent a particular 4.

Try **Double counts**. Every local division gives the same length it did before. The inferred count is now 16 while the lengths still predict 8. One final comparison catches the change.

## What a card means

Every neighboring pair within a chain has a lit lamp. That means one or both of the drawers must be empty. A card lists **all** the empty drawers in one possible explanation. Take every possible card once, up to a blank allowance equal to half the row rounded down.

We study disjoint chains of at least two drawers, with an odd number of odd chains and at least three of them. Under these conditions the whole next layer of cards fits the allowance. The sender must know which drawers were absent from the first layer to assemble B. The recipient gets just the two separate bags of numbers, including repeats.

## Try to fool the supplier

| Compare in the menu | What agrees | What separates them |
| --- | --- | --- |
| West and East | 13 drawers, one smallest card, empty A, eight slips in B | B distinguishes 3 + 3 + 7 from 3 + 5 + 5. |
| North and South | 25 drawers, 48 smallest cards, six 96s in B, 16 slips in A | A distinguishes 2 + 2 + 2 + 3 + 3 + 3 + 10 from 3 + 3 + 3 + 4 + 6 + 6. |
| The earlier tie A and B | 21 drawers, one nine-blank and 33 ten-blank cards | The lowest entry in B is two for one branch, three for the other. |
| A shuffled packet and Two extra sixteens | Every group can be removed successfully | Adding two 16s creates a fourth odd chain. This falls outside the office rule. |

The two cross-office comparisons in the first two rows are paired theorems. Neither envelope on its own is enough to guarantee the correct manual, even when the drawer count, the number of smallest cards and the size of each envelope are supplied.

## Carry it to another desk

Use **Save CSV** to export the current two rows. A dash means an empty envelope. With the [proof tools](MAP.md#replay), check the original [example](seventeen.csv) or make a receipt for your own file.

~~~sh
python3 -B certify.py seventeen.csv --compare examples/seventeen
python3 -B certify.py two-envelopes.csv --save my-review
python3 -B certify.py two-envelopes.csv --compare my-review
~~~

A reviewer supplies the source file independently. The checker regenerates the report and proof texts, compares their bytes, then runs fresh proofs. A change in the order of slips preserves the answer and changes the file receipt. The output folder for a new receipt must be unused.

## Where the evidence stops

The paired proofs start at the [frequency equations](ARGUMENT.md). The derivation from physical cards is a hand argument with a direct check against 75,199 enumerated cards and a larger recurrence test. The browser, CSV reader and Rust program are tested implementations. A successful receipt cannot establish that the office sent every slip or that an explanation actually occurred.

Withholding names does **not** make this anonymous against someone with outside information. The recipient learns the lengths, drawer count and allowance. Use invented counts to explore this exercise.

## Unresolved

Can a supplier always **correct** one damaged slip? See [the next experiment](ONE-SLIP.md) for the current argument and its limits.
