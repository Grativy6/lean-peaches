# Two small counts and no addresses

[Main experiment](index.html) · [Counting argument](ARGUMENT.md) · [Pilot output](results/unlabeled.txt)

**A new hand argument from the tied 21-drawer cases.** The pilot uses complete stacks through 23 drawers. Neither this argument nor its decoder is included in the paired counting laws in this basket.

## What the clerk sends

Let m be the size of a smallest card and M the number of such cards. Both quantities are known locally to the sender. A winning site has at least one spare blank, so the entire next layer of size m+1 is available.

For each drawer count appearances on cards of size m. Send two multisets, retaining repeated values.

1. **First table.** Keep the counts strictly between zero and M.
2. **Second table.** For the drawers whose first count was zero, count their appearances on cards of size m+1. Send these second counts.

Neither table carries addresses. The recipient does not need the cards, the allowance, the row length or even M. The sender must see which drawers were absent from the first layer when constructing the second one. No claim is made for samples of a stack or for a sender who omitted legal explanations.

## Even chains

Consider a chain of length 2d. A smallest cover costs d. Its complement chooses d nonadjacent positions out of 2d. Subtracting 0,1,…,d−1 from the ordered choices turns them into d positions out of d+1. The omitted position gives exactly d+1 smallest covers.

In those covers the two ends of the i-th consecutive pair occur i and d+1−i times, in some order. To see this, the i-th position of the complement is either 2i−1 or 2i. It switches when the omitted position crosses i. Over the chain the count multiset therefore contains two copies of 1,…,d.

Smallest choices are independent across chains. An odd chain has just one cheapest choice. Thus M is the product of d+1 over even chains. The contribution of this even chain to the first table is

    two copies of  M/(d+1), 2M/(d+1), …, dM/(d+1).

Odd chains contribute nothing to this table. All their smallest-card frequencies are either zero or M.

Every even chain’s entries have mean M/2. If the table is nonempty, multiply its mean by two to recover M. If it is empty there are no even chains and M=1. The smallest positive value v belongs to a longest even chain. It gives d=M/v−1. Remove that chain’s entire contribution and repeat using the same M.

## Odd chains

For a chain of length 2d+1, the even positions belong to the unique smallest cover. The odd positions are absent. If position 2i+1 must occur, there are two remaining stretches of even lengths 2i and 2(d−i). Their cheapest covers, together with the chosen position, cost d+1. That spends the one extra blank. Every other chain must use a smallest cover.

So this odd chain contributes the following counts to the second table.

    M(i+1)(d−i+1), for i=0 through d.

The least is M(d+1), at the two ends. The smallest remaining value v across all such entries therefore gives a shortest odd chain, with d=v/M−1. Remove its whole contribution and repeat.

The original 21-drawer tie has no even chains, so M=1. The second tables begin at 2 and 3 respectively. Already the minimum distinguishes the layouts.

## What remains

Together the recovered lengths give the canonical manual, without recovering the original address order. The test [with M supplied](histograms.py) and the [second test with M recovered](two_counts.py) both compare their formulas to 75,199 cards in 260 families. They also reconstruct 23,274 predicted profiles through 43 drawers. Those larger tests use the formulas to generate the data and test inversion only. They do not reconstruct the original stacks independently.

Can we make both the forward frequencies and the inverse reconstruction machine-checkable, including a refusal when the submitted counts cannot come from any winning branch?
