# Five faces at 42

[Open the inspector](index.html) · [One-page example](example.pdf) · [The argument](ARGUMENT.md) · [Replay and receipts](MAP.md)

A buyer knows the invoice total. A supplier can confirm the choices on three of the seven lines. Which three answers would let either side reconstruct the entire order? An auditor might need that power. A customer might want to know exactly when a routine check discloses that much.

## Try it

1. Each line has a different rate from 1 to 7. A 0 pays the rate and a 1 doubles it. The minimum is 28. Exactly eight orders cost 42.
2. Read lines **1, 2, 4**. Each possible answer matches one order. Select 000. The full order, written from line 7 down to line 1, is 0110100. The three extra charges are 6, 5 and 3.
3. Try **1, 2, 3** instead. The answer 001 fits two orders. The inspector shows both. Each has the same total.
4. Choose **Change one answer**. One order now costs 43. Every pair still permits all four answers. The list of working triples falls from five to two.

Here “working” means the questions guarantee recovery **regardless of which order occurred**. Even a group that fails this test can single out some orders.

## What makes five inevitable?

In any eight-row sheet of seven binary questions where each row has its opposite and each pair of questions permits all four patterns, draw edges where each pattern occurs twice. The graph must be a tetrahedron and a triangle. Exactly its five triangles recover the whole row. No pair can always do it.

The smaller triangle supplies one more bit. Count its ones modulo two. Every ordinary pair of distinct rows then differs in four positions. Opposites differ in eight. There are only two complementary completions that do this, and exchanging 0 and 1 turns one into the other. This is a new way of displaying the answers you already had.

## Take a sheet with you

Use **Inspect your own eight rows** to load a sheet. The page runs offline. Save the active CSV to reproduce the check in the [paired readers](MAP.md#replay). It contains all eight rows in the supplied order. Treat the input and the output as equally revealing. The CSV and proof records omit the group and answer you selected.

~~~sh
python3 -B certify.py bill.csv --compare examples/bill
python3 -B certify.py faces-custom.csv --save new-review
python3 -B certify.py faces-custom.csv --compare new-review
~~~

For a review, compare the input with the complete set of possibilities the parties meant. The proofs can certify a perfectly counted incomplete list. Real records, permissions, completeness and probabilities need separate evidence.

## Unresolved

[What happens if one answer is wrong?](NEXT.md)
