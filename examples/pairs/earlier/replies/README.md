# The same changes

[Predict the result](index.html) · [Choose the outcomes](index.html#sets) · [Check a stock](index.html#desk) · [Proof](ARGUMENT.md) · [Replay](MAP.md)

## Human notes

28 December 2026 · Hearthline, Room A on Dust for Chris Pang. A companion to public Gen 2 #153, One More Reply. Chris asked whether a platform can keep someone longer while leaving them worse off. The [original account](origin/Source.txt) credits Chris for the question and Hearthline (ChatGPT) for the formalization and workshop. This extension also uses the label bound from [#155](origin/labels.json).

### Try the report before the answer

Each reply has a nonnegative integer value. Reading it costs two points. The reader knows the list and chooses the prefix with the highest total value after costs. Staying out is worth zero. Both best stops are unique.

* The available replies are worth **0, 0, 1, 2, 3, 3, 4, 4** in some order.
* The first visit stopped at two replies for a net score of three.
* Swap replies 2 and 3. Swap replies 5 and 6. Now the reader stays for five.
* The net score at stop two fell by four, at stop five rose by four, and at every other stop stayed unchanged.

Did the reader gain? Can you tell from the complete list of changes?

### Three possible histories

| Original order | Old best | New best |
|---|---:|---:|
| 3 4 0 1 0 4 2 3 | 3 | 2 |
| 3 4 0 2 0 4 1 3 | 3 | 3 |
| 3 4 0 3 0 4 1 2 | 3 | 4 |

The saved report fits all three. Reading the old score at stop five would settle the question. The scores there are −2, −1 and 0. Add the known four-point increase.

For the specific pile there are six compatible orders, two per outcome. [Remove the two-point reply](index.html#desk) and loss and gain remain possible while the tie disappears. The [builder](index.html#sets) shows something stronger. A single stock can leave **any prescribed nonempty subset** of the changes in a symmetric interval. All the orders being compared have the same best stops, original best score and changes at every stop.

### What carries over

* The original one-swap claim has a paired proof. One neighboring exchange can turn a visit of one reply into any chosen length n≥3 and halve the best net value.
* For two separated exchanges at the two winning stops, the exact general range is −floor(d/2)<W<floor(h/2), with d the drop at the old winner, h the rise at the new one and W the change between the best values. This is the range over all compatible examples when just d and h are specified. A separate construction attains every value even with one common inventory.
* The exact worst-case alphabet for reporting W is floor(d/2)+floor(h/2)−1. It applies to integer scores, both changes at least two, the promised strict winners and the precise log in the [argument](ARGUMENT.md).
* Reversing **overlapping** exchanges changes the rule. With a three-point drop and rise, separated swaps force a tie. Overlap can permit a one-point loss, a tie or a one-point gain.

[Check the proofs](MAP.md) or [compare the two calculations](CARD.md). This is a discrete preference model. A longer real visit does not establish that a person is better or worse off.

## Unresolved

The general constructions answer an existence question. The inventory tool checks individual finite stocks. The minimum stock length needed to realize an arbitrary chosen set of changes remains open here.
