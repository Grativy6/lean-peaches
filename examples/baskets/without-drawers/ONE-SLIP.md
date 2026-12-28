# If one slip changes

[Two envelopes](README.md) · [Edit pilot](results/Distance.txt) · [Scale pilot](results/Peak.txt)

These are **follow-up hand arguments**. Basket 57’s paired proof ends with exact reconstruction and rejection of impossible packets under the equations. The new arithmetic below is a candidate for a separate PEAR.

A counting clerk can lose a slip, insert one, or change the value on one slip. A replacement stays inside its envelope. Order is free. What is the smallest number of edits that can turn one valid packet into a different valid packet?

## A first surprise · B alone gives M

For an odd chain with factor a ≥ 2, B gets the a numbers

    M j(a+1−j),   1 ≤ j ≤ a.

Let g be the greatest common divisor of all entries in B. Each chain includes Ma and 2M(a−1). Their gcd divides 2M. Every entry is divisible by M. The only possibilities are g=M and g=2M. The latter occurs exactly when all the factors in B are even, since j and a+1−j then have opposite parity. If any factor is odd, its endpoint Ma excludes 2M.

Let H be the maximum raw entry. Count how often H and H−g appear. This rule uses **exactly one grid step down**. Do not skip an empty bin.

| Observation | Inferred scale |
| --- | --- |
| H=g, or H and H−g have equal multiplicity | g/2 |
| Otherwise | g |

Here is the peak argument. Write a for the largest factor. The maximum of j(a+1−j) strictly increases with a.

- If a=2d, the two central entries have height d(d+1). For d≥2 the next two have height d(d+1)−2. A shorter block reaches at most d².
- If a=2d+1, the central entry has height (d+1)². The next two reach (d+1)²−1. A shorter block reaches at most d(d+1).

First take g=2M. All factors are even. When d=1 the only value is 2M=g. For d≥2, the next bin H−g gets exactly two entries per longest block. The next **eligible** smaller factor is at most 2d−2 and reaches only d(d−1), strictly below d(d+1)−2. The two bin counts agree.

Now take g=M. Some factor is odd, so the largest is at least three. In the even case the next bin is empty. In the odd case that bin has twice the multiplicity of the top. In neither case is H=g. This proves the rule. Once M is known, B can be peeled as in the main proof. The even chains can still differ, as North and South demonstrate.

The [numerical check](recover_scale.py) counted all four patterns over 33,727 layouts through 45 drawers. The smaller direct comparison used all 260 stacks through 23 drawers.

## A second surprise · the candidate distance is three

For two bags cancel equal entries as many times as possible. Inside one envelope, replacement pairs one unmatched old entry with one unmatched new entry. The minimum cost is therefore the larger of the two unmatched sizes. Add these costs for A and B. This metric assumes two separately labeled envelopes.

Suppose there are at most two edits between two valid packets.

**Different first envelopes.** In A every value occurs an even number of times. Any difference costs at least two edits and leaves B unchanged. By the peak argument both packets therefore have the same M.

If the A sizes agree, the only possible difference at cost two replaces two copies of one value by two of another. This changes the sum, whereas every A has mean M/2 when nonempty. If the sizes differ, the larger adds two equal entries x. The identity twice the sum equals M times the size forces 2x=M even when the smaller bag is empty. The pair is exactly one extra factor-two block at this fixed M. Peeling at fixed M uniquely identifies the even factors, independently of the product check. Adding this block doubles the product, contradicting the shared M.

**Identical first envelopes.** Their M is the same by the main proof. Cancel common odd-chain factors. Removing identical contributions leaves the same unmatched counts. If factors remain, take the largest remaining a. It occurs on one side only.

- For odd a=2d+1 ≥ 3 the top three entries exceed the peak of every shorter block. They require at least three edits.
- For even a=2d ≥ 6 the top four entries exceed d², so at least four edits are needed.
- For a=4 a single block contributes M times [4,6,6,4]. Two such blocks already cost at least four. With one block the two 6s exhaust the available cost on that side. The other side must supply at least two 4s. Each requires a factor three, supplying at least four 3s in total. Common factors were canceled, so none of these 3s can be matched.
- For a=2 only factor-two blocks remain. The two original odd-chain counts were both odd. Their difference is even, forcing at least two uncanceled blocks on one side, costing at least four.

**Three suffice.** Start with 3 + 3 + 3. In B replace two 2s with 3s and insert a 4. This is the valid B for 3 + 3 + 5. Both A envelopes are empty. No drawer count was promised externally.

This argument would make one-slip correction unique under the stated operation costs. It does not identify the person responsible, prove that only one slip was damaged, or make the current reader repair it automatically. A side-to-side transfer priced as one operation is a different question.

## Bounded test

[The program](distance.py) formed 75,425 distinct subpackets by deleting zero, one or two tagged slips within each of 1,954 valid packets through 31 drawers. None was shared between different packets. Any path of at most two edits would leave a common subpacket obtainable by at most two deletions on each side. A separate check confirms the three-edit example. This finite comparison also excludes some stronger edits in that range. The general hand argument above uses the stated within-envelope price.
