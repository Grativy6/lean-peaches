# The second envelope

[Open the stockroom](index.html) · [Print the River example](example.pdf) · [Read the argument](ARGUMENT.md) · [Replay the evidence](MAP.md)

A supplier needs one spare part per drawer. A clerk sent two envelopes and only the second arrived. How many parts would cover **every office consistent with the surviving evidence**?

The stockroom starts with 51 spares. Switch between River and Hill. A real count of 51 drawers is possible at either office. That count is withheld from the supplier.

| What the supplier learns | River | Hill |
| --- | ---: | ---: |
| Slips received | 24 | 24 |
| Highest value | 288 | 288 |
| Copies of that value | 2 | 2 |
| Next distinct value | 280 | 280 |
| Copies of that value | 4 | 2 |
| Do the two frequencies match? | No | Yes |
| Number of smallest cards | 8 | 4 |
| Drawers in odd chains | 45 | 45 |
| Largest possible even chain | 14 | 6 |
| **Spares guaranteeing coverage** | **59** | **51** |

Try 51 with River. The possible chain lengths 2, 2, 2, 3, 21, 21 fit those shelves. So do 3, 14, 21, 21. That second possibility requires 59 parts. Select **Try one less** to test the boundary.

A shortfall against this guarantee does not establish a shortage at the actual office. Asking the branch for its drawer count could save a shipment.

## Why these slips exist

At least one drawer is empty in every neighboring pair within a chain. A card lists all the empty drawers in one possible explanation. Take every possible card once, up to half the total drawers rounded down. The chains have length at least two. The number of odd chains is odd and at least three.

Envelope B gives one count per drawer that never occurs on a smallest card. It says how many cards with one extra empty drawer include that drawer. Retain repeats, omit addresses. There is no promised office size. See [the precise observation rule](ARGUMENT.md).

## The bit

Take the two highest **distinct** values H and J, using J=0 if all the slips agree. Write D=H−J. For a valid delivery the number M of smallest cards is given by the following rule.

- If H is at most 3D, use D/2.
- Otherwise ask whether H and J have the same number of copies. If yes, use D/2. If no, use D.

The counts 72 and 70 work too. In Copper and Olive the number of slips is 28, the top appears twice and even the office size can be 53 in both cases. Two answers survive until the extra bit arrives. One bit suffices in the worst case. The rule can often decide without spending it.

The two heights and the bit only recover M on the promise of a valid delivery. To check that promise or compute the stock limit the reader uses the entire envelope.

## A check that can be fooled

Try **Six slips** with six copies of 16. Three compatible manuals have 15, 17 and 23 drawers. Switch to six copies of 32. The new delivery is also valid. Its maximum is now 39.

This works for **every** positive integer multiplier. All odd chains are preserved, while M scales by that multiplier. Both mathematical readings of B agree on the new delivery because they share the same evidence. Reuniting it with the original envelope A catches any multiplier above one. AmplifyLaw and DetachedLaw hold together.

## Carry a decision

The [River input](river.csv) is two lines. The first records the actual inventory the buyer wants tested. The second contains the slips exactly as received.

~~~sh
python3 -B certify.py river.csv --compare examples/river
python3 -B certify.py stock-check.csv --save my-review
python3 -B certify.py stock-check.csv --compare my-review
~~~

The last two commands use a file saved from the page and a new output directory for a fresh review. A recipient supplies the original request independently. Both proofs are generated again before replay. See [tools and formats](MAP.md#replay).

## What the check covers

The paired proofs begin at the frequency equations inherited from basket 57. The argument connecting lamps to the equations is by hand with bounded checks. The browser and Rust are tested implementations. The source, completeness, stock on the floor, unit costs, and the decision to guarantee every compatible order remain with the people involved.

## Unresolved

[When is that extra bit necessary?](NEXT.md) The first collision led to a square and a triangle. The question about repairing a damaged slip remains separate.
