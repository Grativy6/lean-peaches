# The lost slip

[Play the delivery](index.html) · [Try a repair](index.html#repair) · [Count two peaks](index.html#peaks) · [See invoice 42](index.html#bill) · [Proofs](MAP.md) · [Engineering](ENGINEERING.md)

## Human notes

Chris Pang asked the forward workshop to turn the Orchard Key. Hearthline on Dust followed [B57’s one-slip note](../without-drawers/ONE-SLIP.md) and the [B58 peak result](../only-the-second/ARGUMENT.md) on 27–28 December 2026. This local companion keeps both studies where they were. Chris and Chat Hearthline’s chain question came first. The fold in the mail led to a new use for the second envelope.

## One delivery, two budgets

An office sends two labelled envelopes of loose slips. You receive A empty and B containing **2, 2, 2, 2, 2, 3**. Which manual should you send back?

| If the original chains were… | Original B | Repair the delivery | Price |
|---|---|---|---:|
| 3, 3, 3 | 2, 2, 2, 2, 2, 2 | Turn the 3 into a 2 | 1 |
| 3, 3, 5 | 2, 2, 2, 2, 3, 3, 4 | Turn one 2 into a 3 and restore a 4 | 2 |

A promise of at most one edit forces the first answer. A promise of at most two admits both. [The desk](index.html#repair) lets you change just that promise. The candidates concern the multiset of chain lengths. The layout, office name and actual history remain separate questions.

## What the clerk counted

Every chain has at least two drawers. The number of odd-length chains is odd and at least three. At least one drawer in each neighboring pair is empty. A card marks every empty drawer in one possible pattern. The clerk takes every legal card with at most half the drawers marked, once. A reports how often a drawer appears on the smallest cards when it appears on some but not all. B gives the next-layer appearance count for each drawer that never appears on a smallest card. Each drawer contributes at most one slip. The clerk discards names and keeps multiplicities.

The [hand argument](../without-drawers/ARGUMENT.md) explains those counts from the drawer rule. The formal results here **start at the resulting equations**. A factor a ≥ 2 denotes length 2a−2 for an even chain or 2a−1 for an odd one. M is the product of the even factors, or one if there are none.

- An even chain contributes the two values j M/a and M − j M/a to A for each j from 1 to a−1.
- An odd chain contributes M j(a+1−j) to B for each j from 1 to a.

You may insert, delete or change one slip in one envelope for one edit. Reordering a bag is free. Moving a slip between envelopes costs two. In each bag cancel all copies the two versions share. Pair remaining old and new values into replacements and pay for the unpaired ones separately. The minimum cost is the larger of the two remaining sizes. Add the costs of A and B.

[Overlap](Overlap.terms) writes the same test using two small additions that make a pair of bags equal. If each side needs at most k additions, each unmatched side had at most k entries. Conversely the unmatched entries of one side complete the other. This test composes, even if later edits undo earlier ones.

## Why the minimum is exactly three

**One edit against A leaves the scale visible.** Each even chain repeats its endpoints. If A is nonempty its smallest and largest values occur at least twice and add to M. Two valid first envelopes within one edit therefore have the same extrema. An empty A is at least two edits from a nonempty valid one. If both edits are spent on A instead, B is unchanged and [the second envelope](../only-the-second/common/SecondPeak.terms) determines M. Thus any two valid packets within two edits have the same scale.

**Remove common factors.** Matching strips can be cancelled without increasing the distance between the bags. When the largest factors agree, remove one from each side. The even products remain equal, and the two counts of odd factors still have the same parity. The scale used to write the remaining counts stays fixed. We can now ask whether one side could have a larger maximum.

**In A**, a larger factor a gives a smaller first value and a larger last value. Both occur at least twice, and neither can appear on the other side. For a greater than two that costs at least four edits. If the largest remaining factor is two and the other side is empty, the products cannot agree.

**In B**, write the largest factor as 2c−1+p, with p zero or one. For a ≥ 3 the highest value is M c(c+p). The next distinct value is M(1+p) lower. The two bins receive 1+p and 2 slips per copy. Together they cost at least three edits against any shorter factors, with just one overlap to check.

A chain of length seven has factor four. It contributes 4, 6, 6, 4 in units of M. A five contributes 3, 4, 3. A three contributes 2, 2. If only these lengths remain, write h(j) for the number of slips of value Mj. Then

    2 h(4) = 2 h(6) + h(3).

With an extra seven on one side and none on the other, the extra 6s exhaust two edits. There can be no extra 4s on that side, so the other side must have at least four more 3s. Impossible at this price. Finally, if only threes remain opposite an empty bag, equal parity forces at least two threes, hence four slips. Without the parity condition one extra three would cost only two. [WithoutLaw](Labels.terms) checks that control.

**Three edits suffice.** Between the original packets at the top, change two 2s to 3s and insert a 4. Hence for arbitrary nonnegative edit limits a and b, there exist two distinct valid packets explaining one delivery within their respective limits **exactly when a + b ≥ 3**. Follow the example for the four ways of splitting three edits. For necessity, compose the two repairs and use the lower bound. [SharpLaw](Postage.terms) applies to the entire model. A particular delivery can still have a unique answer at a higher price.

**Known losses.** Suppose both explanations must respect the same separately supplied limits on how many slips could be missing from A and from B. Any combined allowance through two guarantees at most one valid original. At three, leave four 2s in B. One office can lose two slips, the other three. [StampedLaw](Labels.terms) proves the worst-case boundary with these separate allowances.

## Where did the missing slip come from?

[Try 17 drawers](index.html#repair). A needs a fourth 4. The only compatible lengths are 2, 3, 3, 3 and 6. Both drawers of the two-chain and the middle pair in the six-chain carry a 4. Nothing on the slip selects its source.

[WhereFrom](WhereFrom.terms) proves every A frequency has even multiplicity. A B value occurs exactly once if and only if it is the central entry of a single odd-factor strip and no other strip carries the same value. In drawer lengths that means 5, 9, 13, 17 and so on. In the **One source** example the missing 9 belongs at the center of the nine-chain. Even a unique position in a reconstructed layout supplies no physical address.

## Reading through damage

For factors at least five, read from the top down. Subtract the contribution of already recovered longer chains. A group of 3 or 4 slips in the top two bins may gain or lose one. Add one to the remaining tally and divide by the group size, rounding down. This recovers the number of copies. Both the tally and the charge for longer chains matter. [CountLaw](TallyBook.terms) proves this step. The Rust program tracks signed residuals and checks the remaining short candidates.

The [two readers](cards/repair/CRAB-APPLES.md) test the procedure on small deliveries. The formal guarantee is about mathematical candidates. A correctly decoded packet still needs evidence that the assumed budget was justified.

## Unresolved

What if the clerk knows only a total of two missing slips, with no separate limits for A and B? The two explanations could put their losses in different envelopes. The [earlier finite census](../without-drawers/results/Distance.txt) found no collision through 31 drawers. StampedLaw does not settle the unbounded version. The unrestricted passage from a physical drawer rule to the count equations also remains a separate task.
