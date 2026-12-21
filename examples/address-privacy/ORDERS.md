# Who decides the order?

[Try the reversal](index.html) · [Read the model](README.md) · [Compare the clocks](CLOCKS.md) · [Proof map](MAP.md)

Keep the number of labels at k and the number of turns at n+1. Each of the n joins is assigned to a label. Adjacent joins require different labels. The recipient knows how addresses map to labels. The writer may choose a whole layout before the message begins.

The order describes the **layout**. The senders are still free to request any sequence of labels.

## Four different promises

| What the reader must cover | Addresses for 17 labels and 17 turns | Fixed-width bits |
| --- | ---: | ---: |
| Reader may be tailored to a feasible agreement | 273 | 9 |
| One repeating reader, any feasible caps, order free | 423 | 9 |
| One arbitrary permanent reader, any feasible caps, order free | 273 to 423 | 9 |
| One permanent reader, every legal ordered block plan | 529 | 10 |

The first, second and fourth prices are exact. The third row records a range over reader designs. An address count includes skipped slots up to the last address.

## The same reader can save 208 slots

Use the repeating reader that labels address j with j modulo 17. On the [longest route](index.html) the shared labels, in order, are

```text
15 13 11 9 7 5 3 1 16 14 12 10 8 6 4 2
```

A group of 17 distinct labels starting at address p cannot end before p+16. Its earliest exit is the first occurrence of the required label at or beyond that threshold. Every other label can take its first position at or above p. After the final join we need 17 slots including that join.

In the displayed order, every join costs 32 steps. The final group starts at 512, so the total is 529. Backward, each join costs 19. The final group starts at 304, so the total is 321. [Direction.price_of and Direction.flip](Direction.lean) show that no clever placement on this repeating reader can reduce either number for the specified order.

## Why every ordered plan needs that much room

For k ≥ 3, covering every order costs exactly

```text
k + 2n(k − 1).
```

The repeating reader achieves it. After the mandatory k − 1 advances through a group, at most k − 1 more find the prescribed exit. [Shared.sufficient](Shared.lean) constructs the groups.

The lower bound is harder. The reader could put its labels anywhere, and the writer gets to see the whole plan in advance. The proof keeps two partial plans with distinct last labels. One forces an exit at or beyond position P. The other forces an exit at or beyond P − 1. At the first join, k possible last labels all need positions at least k − 1, giving P = 2(k − 1).

For the next join let x be the first plan’s last label. Every new last label except x can extend that plan and requires an exit at or beyond T = P+k−1. To request x, extend the other plan. This permits one apparent exception at T−1.

If the reader puts x there, any other plan trying to exit at exactly T needs all k positions from P through T. Its entrance at P already reads x. The copy at T−1 wastes a position inside that group. There is no longer room for all k labels. If the reader puts a different label there, x cannot use the exception.

For counting purposes we can therefore charge the exceptional x to position T without competing with any other exit. We again have k possible last labels requiring distinct positions at or above T. The last two force bounds at least T+k−1 and T+k−2. This proves the next step of the induction. The prefix argument holds for every layout that realizes the specified prefix, even with advance knowledge of the remaining joins. See [Gap.repeat_cost](Gap.lean), [Chase.advance](Chase.lean) and [Fixed.exact_size](Fixed.lean).

With just two labels, successive joins have to alternate. [Two.exact_size](Two.lean) gives two addresses without a join, then n+3 for positive n.

## What changes if only the counts matter?

On the repeating reader, give each label a cyclic rank of (a+1) modulo k. A descent in this rank can cost another pass through the k labels. Reverse the sequence. Every adjacent pair that descended now ascends. One orientation has at most floor((n−1)/2) descents. That gives the following upper bound for n ≥ 1.

```text
(n + 2 + floor((n − 1)/2)) k − 2
```

For k ≥ 4 the bound is tight on this reader, even for devices allowed to use more than a preplanned block schedule. Give all the shares to labels k−2 and k−4, alternating, with k−2 getting the extra share when n is odd. The forced path of largest immediate outputs must use those counts. Every crossing in one direction advances at least one complete period in the quotient, and the other direction advances at least two. [Alternation](Alternation.lean) and [CyclePrice.price_iff](CyclePrice.lean) charge both directions.

For 17 labels that is [agreement 452](index.html#452). Starting with 13 costs 423 and starting with 15 costs 438. Trying both orientations is enough for the bound. We make no claim that these are the two best orders for a general agreement.

## Why seventeen appears twice

Set k = n+1 = 2^p+1 with p ≥ 1. The tailored size and the permanent ordered size are respectively

```text
2^(2p)   + k
2^(2p+1) + k.
```

Both cross a bit boundary by exactly k addresses. At p=4 the numbers are 256+17 and 512+17. [Threshold](Threshold.lean) proves the whole family. No primality assumption enters the argument.

## Unresolved

Can a permanent reader with a nonperiodic label sequence and freedom to choose the order improve on 423? The 529 lower bound requires a different promise, since it allows an adversary to prescribe each join.
