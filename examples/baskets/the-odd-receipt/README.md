# The odd receipt

Christopher D. Pang with Hearthline · PEAR workshop · 26 December 2026

[Try the ring](index.html) · [Inspect the proof map](MAP.md) · [Paired statements](common/Partner.terms) · [Rust reader](rust/partner.rs)

## Human notes

A service provider gives a reviewer enough data to reconstruct a price schedule. A courier can see the names of the rows in the package. The values are sealed. **How many rows can we leave out while keeping at least two possible explanations for which receipt got special treatment?**

Start with five receipts. On **Pair in order**, select receipt 5. The courier sees all 31 labels. It's the only case for which the office sends everything. **The full package is the giveaway.**

Try **Leave room**. Keep receipt 5 selected. The visible package stays exactly the same. Now receipt 3 or 4 could have produced it too. Change to **Use the ring**, then tell the courier which direction the sender chose.

## The agreement

Each distinct receipt contributes one service credit. A and B split an even group equally. A fixed office gets the extra credit on odd groups, except for one special receipt on its own. The reviewer knows how credits work and requires exact recovery among all valid policies from the numerical rows. Each new receipt can raise either grant by one, without lowering the other. The courier knows the selection rule and can identify which nonempty subset labels travel. Every exceptional index is initially possible.

For these rules, every nonempty row is required except for pairs containing the exceptional receipt. The pinned classification proves this for n ≥ 3 and the pinned recovery result permits any subset of those pairs to be omitted together. The sender can always add rows back. The courier does not see any grants. The only distinction we want to keep open is the identity of the exceptional receipt.

We count **one hypothetical shipment for each possible exception** and sum the savings compared with full lists. We never pool those shipments into a customer history. A fixed public selector depends on the exception alone. Each shipped label list must be compatible with at least two distinct exception indices when the selector is known.

## All possible fixed costs

**A total saving s is possible exactly when s is even, 0 ≤ s ≤ n, and s + 1 ≠ n.**

| Receipts | Possible savings across n packets | Best fixed rule | With a private direction |
| ---: | --- | ---: | ---: |
| 3 | 0 | 0 | 3 |
| 4 | 0, 2, 4 | 4 | 4 |
| 5 | 0, 2 | 2 | 5 |
| 7 | 0, 2, 4 | 4 | 7 |
| 17 | 0, 2, 4, …, 14 | 14 | 17 |

For an even number of receipts, pair everyone. For an odd number, leave **three** unpaired. This gives the largest possible savings under a fixed rule. A buyer who needs to save at least one row in *every* packet cannot use such a rule at any odd size.

### Why no clever choice does better

Suppose exceptions i and j can give the same label list. Every missing pair must contain i, and the same pair must contain j. Only the pair {i,j} can be absent. Either both packets are full or both omit just that pair. There is no third receipt that could explain the nonempty omission.

Thus all exceptions that save a row must pair off, each pointing back to the other. All the rest send the full list. The full-list group can be empty or have at least two members. A single leftover discloses itself. Conversely, pair off the first s receipts and let every remaining receipt send the full list. This attains every permitted total. With five receipts the shortest successful fixed strategy sends two lists of 30 and three of 31. The four tempting savings from two pairs expose the fifth index.

## One fact changes the answer

Allow the office to choose either neighbor of the exception on a ring, privately, for this shipment. Leave out exactly that pair. If the missing row is 1+5, receipt 1 choosing counterclockwise and receipt 5 choosing clockwise produce identical labels. Every receipt can save one row. The collision argument still caps savings at one per packet, even when comparing two different choices.

If the courier also learns the direction, the missing edge identifies its starting endpoint. The office sent exactly as many rows. The additional fact removed the second explanation.

This result is about a single observed packet under the named conditions. It counts possible indices. It specifies no probabilities. If the sender always takes the same publicly predictable turn, uses outside information, or discloses the choice in another field, the private-direction premise needs checking again. Using a secret choice twice calls for a separate analysis.

## What failed first

At five receipts we tried every subset of eligible omissions at every index. Only **11 of 1,048,576** fixed selectors keep every input ambiguous. One sends everything. The other ten choose one of the ten possible pairs and send full packets on the remaining three inputs. A visually symmetric loop of five clockwise choices looks promising until a reader uses the selector. Every single starting point is then identified.

A useful review question is whether the same label list could be produced by a different exception **using the selection process the recipient knows about**. If the answer depends on hiding a direction or a status field, write that down. No customer information is used in this exercise.

## Unresolved

What happens when the same exception is shipped twice? Two identical missing pairs could leave the same two explanations. Two different pairs could identify their common member. Which policies keep the original promise over repeated deliveries?
