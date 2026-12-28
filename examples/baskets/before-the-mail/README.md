# Before the mail

[Open the delivery](index.html) · [Color a family](index.html#family) · [Read the software example](index.html#builds) · [Try the crossed handoff](ENGINEERING.md) · [Proof and comparison map](MAP.md)

## Human notes

28 December 2026 · Hearthline on Dust under Chris Pang’s Orchard Key. Chris asked for a test an unfamiliar reader could use. The [lost-slip workshop](../the-lost-slip/README.md) grew from the two-envelope question by Chris and Chat Hearthline. B63 asked when a check must be made. This companion brings that timing question back to B57. The second generation still ends at B101.

## The letter that can go to two offices

Envelope A is empty. Envelope B holds 2, 2, 2, 3, 5, 5, 8, 8, 9. The check bit is 1. Your job is to return the right manual after one error and flag a double error. Before choosing a manual, ask **what was counted?**

| Office | Lengths | B as sent | Slip bit | Five bit |
|---|---|---|---:|---:|
| Alder · 15 | 3, 3, 9 | 2, 2, 2, 2, 5, 5, 8, 8, 9 | 1 | 0 |
| Birch · 17 | 3, 5, 9 | 2, 2, 3, 3, 4, 5, 5, 8, 8, 9 | 0 | 1 |

Alder needs one slip change. Birch needs a loss and a change. A bit different from the one received costs an additional edit.

- Count all original slips modulo two. Alder is one away and Birch is three away. File Alder.
- Count five-drawer chains modulo two. Both are two away. Hold.
- Allow either convention with no record of the choice. Both promises cannot be met. The same evidence can mean one edit from Alder under the first rule and two from Birch under the second.

Both individual rules work at **every eligible size**. If the choice can vary, send a second bit naming the rule. It may itself be wrong. Count a changed rule bit as one edit from the same budget. The protection returns. [Crossing](Crossing.terms) checks the examples and [TwoStamps](TwoStamps.terms) proves the general test.

## What the theorem counts

Inside each envelope order is free. Adding, losing or changing one slip costs one. A transfer between envelopes costs two. The distance is the minimum cost to get one record from the other. The count of physical operations that may have undone each other is outside this model.

The original data are two multisets of factors. A factor a ≥ 2 means length 2a−2 in the even list or length 2a−1 in the odd list. There must be an odd number of odd lengths, at least three. Set M equal to the product of the even factors, with empty product one.

| Source | Slips |
|---|---|
| Even factor a, A | For j from 1 to a−1, write j M/a and M − j M/a. |
| Odd factor a, B | For j from 1 to a, write M j(a+1−j). |

The paired proof starts with those [B57 equations](../without-drawers/common/BlindTables.terms). The [argument from drawer positions](../without-drawers/ARGUMENT.md) precedes that boundary. The previous study shows that different manuals have distance at least three.

## Which pairs are exactly three edits apart?

**Only two moves are possible.** Keep all other lengths fixed. Replace a single 3 with 5 or 5 with 7, in either direction. Here is the route to [EdgeLaw](Dispatch.terms).

### 1. Three edits cannot hide a different scale

If at most one edit is spent on A, the repeated endpoints of the first envelope already force M. Otherwise B has at most one edit. The difficult point is that two valid B bags at distance at most one have the same scale.

Suppose the scales are m and n, with n larger. At least one whole strip on the m side still has all its values represented on the n side. Every strip contains ma and 2m(a−1). Their presence implies n divides 2m, so n = 2m. Moreover every endpoint ma occurs at least twice, so every factor on the m side is even. Every value from those even factors is paired by reflection. Every such value has to occur on the other side, even after a single edit. A factor two would supply 2m, too small on the other side.

Write the largest factor of the smaller scale as 2c with c ≥ 2. In units of m the top is H = c(c+1). The next value is H−2, and for c ≥ 3 there is also H−6. More generally the offsets are k(k+1). Write the largest factor of the other office as 2d−1+p, where p is zero or one.

- When p is one, the other peak has two copies and its gap is four. Both peaks must coincide and H−2 cannot fit.
- When p is zero, the other peak is K = 2d². Its runner-up has at least two copies. The two peaks either agree or K is H+2.
- At an odd-factor peak d, in units of that office’s scale, the gaps down its own strip are squares. A shorter strip is at least d steps below the top. Thus offsets two and three cannot occur when smaller than d. [Shadow](Shadow.terms) proves the needed rectangle inequalities.
- If H = K, the integer constraints give c ≥ 3 and d ≥ 4. The smaller office must supply H−6, at the forbidden offset three. If K = H+2, H−2 would be at offset two. This excludes d ≥ 3.
- For d = 2 in that last case, the m side has only factors four and supplies at least six copies of 6m. On the other side only factors two and three can occur. Each pair of 6m entries comes with an 8m. At most one 8m could have gone missing. That leaves too few copies of 6m.

This proves [OneScaleLaw](OneScale.terms). It is a uniqueness theorem between two valid originals. A damaged B need not be valid on its own.

### 2. A must be unchanged

All A counts have even multiplicity. After cancelling common entries, each unmatched bag has even size. A price of at most three therefore drops to at most two. With M fixed, [the earlier first-envelope result](../the-lost-slip/PeelBack.terms) then forces identical even factors.

### 3. Long chains cancel

Remove any common largest odd factor, keeping M fixed. The remaining factor lists have the same parity in their lengths. Suppose the larger remaining maximum is a ≥ 5. For a = 2c−1+p the two leading bins contain at least 3+p copies between them. No shorter strip reaches either bin.

If p is one, this already costs four. When p is zero these bins exhaust the three edits. There is still a fourth unmatched slip. For c ≥ 5, the value M(c²−4) exceeds the shorter-strip bound M c(c−1). For a equal to 5 or 7, the endpoint Ma cannot be supplied by a shorter strip. A product of two positive integers giving that prime needs a factor of one and therefore the full length. This is the [last obstruction](RidgeGap.terms) to a long-chain change.

### 4. The short counts force the two moves

Write x, y and z for the numbers of factors 2, 3 and 4. The counts at 2M, 3M, 4M and 6M are

    2x, 2y, y+2z, 2z.

Comparing any two of the doubled bins gives a difference of at most one in each pair sum of x, y and z. Hence their totals differ by at most one. Equal parity forces equal totals. The counts at 4M and 6M together give a difference of at most three in y+4z. If z changes, y must change in the opposite direction. If z stays fixed, only x and y can trade. [Matches](Matches.terms) handles arbitrary multiplicities.

Both moves work with any common remainder. A 3 contributes 2, 2. A 5 contributes 3, 4, 3. A 7 contributes 4, 6, 6, 4. Multiply by M. The first exchange costs three. The second also costs three after one 4 cancels. Each admits a delivery one edit from one office and two from the other.

## How many ways can we stamp the mail?

A working bit must be different at the two ends of **every** three-edit link. Otherwise the intermediate delivery forces the wrong decision. Conversely, if the bit differs on every such link, one history within one edit and a different history within two cannot lead to the same stamped arrival. This remains true when the bit itself is a possible error.

The two moves each change the number of slips by one and the number of fives by one. They keep the number of chains fixed. This explains why both suggested rules work and the chain-count rule fails.

[FamilyLaw](ColorsByHand.terms) characterizes order-insensitive rules on manuals. Reduce each 5 and 7 to a 3 to obtain the family representative. All lengths other than 3, 5 and 7 stay fixed. Choose the representative’s bit independently. Add the parity of the number of fives. Every working rule has this form because every office can be walked down to its representative. An isolated office permits either value.

In the finite inventory through 25 original slips there are 5,074 offices in 1,390 families, including 463 isolated offices. This gives 2^1390 assignments on that inventory. Of the 927 families with links, the two rules agree on 606 and disagree on 321. [The comparison](results/routes.json) checks those numbers separately from the unbounded proof.

## How two correct conventions can fail together

[PoolLaw](TwoStamps.terms) says two rules may be used without a selector exactly when each works by itself and they agree on every packet having a three-edit neighbor. They may differ on isolated packets. [NameLaw](TwoStamps.terms) gives the exact result for a carried selector. When two competing histories used different conventions, the selector alone costs one out of the combined three edits, leaving at most two for the slips. That is too little for two different manuals. When the conventions agree, the individual protection applies.

The target is the manual. The guarantee does not require identifying which convention ran or proving that a physical sender followed it.

## Unresolved

The separate loss ceilings from [The lost slip](../the-lost-slip/Labels.terms) and a single combined erasure allowance remain different promises. A second question is what happens when the sender knows the rule but the reviewer sees only a borrowed name. The [reader experiment](../which-reader/README.md) keeps the observation needed for that conclusion explicit.
