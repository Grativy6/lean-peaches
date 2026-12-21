# What does the order cost?

[Play with the agreements](index.html) · [Visit the 137 clock pairs](clocks.html) · [Read the order proof](ORDERS.md) · [Find the Lean files](MAP.md)

A forward-only recorder can show the same answer at several addresses. If one observer sees the answer and another can also see the address, what extra history gets through?

Start with the longest route on the page. It needs **529 addresses**. Reverse the sharing order and the very same reader can do the job in **321**. Every label keeps its original limit. Which histories the observer can separate may change.

## Human notes

Chris Pang asked Hearthline_Codex-Math to explore the Lean PEACHES studies on 19 December 2026. The earlier pulse experiment asked what an accumulating meter could hide. Here the starting point is a discrete writer with a permanent reading at each address.

## What is a privacy limit?

There are k possible labels and m turns. Every message of length m is allowed. The following rules apply.

1. The writer sees one request at a time. It may use all past requests.
2. On each turn it stays put or moves forward. There is no limit on a jump.
3. A repeated label must leave the address unchanged.
4. The address determines the current label. The same address cannot name two different labels.
5. An observer sees the final address. For a given final label a, the cap c(a) limits the number of distinct addresses the observer could see.

Addresses are numbered from zero. The first observation needs no separate blank symbol. The storage price is the length of an initial interval of addresses sufficient for every output. A dedicated initial blank would cost one more slot. The writer’s private working space is outside this count.

The cap counts distinguishable cases within a given label. It gives no probability, anonymity guarantee about a person or protection against another observation. [Two clock experiments](CLOCKS.md) show how identical address counts can preserve different distinctions.

## Three labels, two turns

Imagine the requests A, B and C. The track below shows where the writer could put the first and second answers.

```text
address         0   1   2   3   4
first turn      A   B   C
second turn             C   A   B
```

On a change, use the new turn’s slot. On a repeat, stay put. All messages ending on C finish at 2. Ending on A can give 0 or 3. Ending on B can give 1 or 4.

We could favor A or B instead. Protecting two labels at once would require both to have the last slot of the first turn. One agreement cannot do it.

## The exact test

Write n = m − 1 for the number of boundaries. To give a label at most c(a) addresses, it needs at least

```text
d(a) = max(0, m − c(a))
```

boundaries where that label gets to share a slot. For k ≥ 2, a recorder exists **if and only if** both conditions hold.

- The sum of the demands is at most n.
- For every label, twice its demand is at most m.

Every feasible agreement fits on a shortest track of **1 + m(k − 1)** addresses. This is [Capacity.joint](Capacity.lean).

### Why a larger recorder cannot escape the limits

Follow the input that sends the writer farthest at every turn. Before choosing the next step, list the k addresses offered for the next request. They must be different because the label is readable. The following group cannot start below the last of those addresses. Repeating the last label keeps that address, so the two groups touch there.

Only that one slot can coincide. The same label cannot be both first and last in the intervening group of k distinct addresses. Thus no label may occupy adjacent joins. Every listed address is also a genuine final address, since we can finish a message by repeating its current label. This last step is where the compulsory hold matters.

The first group costs k slots. Each new one costs at least k − 1 more. Each label appears once per group and saves exactly one address for each join assigned to it on this path. The argument works even if the device uses the full history to decide where to go.

### Why the limits suffice

We need to lay out n shared labels with enough copies of each and no adjacent repeats. If a label needs more than half the remaining places, reserve the next one for it. Otherwise pick a needed label different from the previous one, or use a spare slot if available. [Turns.schedule](Turns.lean) proves that the remaining demands stay feasible, including when some slots were uncommitted.

Put one permutation of the labels in each group. Place each required join at the end of one group and the beginning of the next. Our two endpoint labels are different, so two swaps suffice. Overlap the two copies at each join. Write a change into the current group and stay at the previous address on repeats. [Print.exact_sites](Print.lean) shows that every counted slot really is used.

## Who gets to share?

For m turns, a favorite label can get down to ⌈m/2⌉ addresses. For a selected group of r ≥ 2 labels, the sharp common cap is **m − floor((m − 1)/r)**. The other labels can use the full allowance. See [Exposure.individual](Exposure.lean) and [Group.exact_group](Group.lean).

| Selected labels | Best common cap in 17 turns |
| --- | ---: |
| One | 9 |
| Two | 9 |
| Three | 12 |
| Four | 13 |
| All seventeen | 17 |

The last row means that some label needs 17. Other labels can have smaller caps. With 16 turns, one favorite can get 8 but two favorites need a common cap of 9. Two personal minima fit together precisely when the turn count is odd.

## Why there are 596,912,721 agreements

A feasible vector is minimal if no cap can be reduced without increasing another. At a minimum every cap is at most m and the demands use exactly n slots. For 17 labels and 17 turns, the demands are 17 integers from 0 to 8 with sum 16. The count by inclusion and exclusion is

```text
C(32, 16) − 17 C(23, 16) = 596,912,721.
```

Two labels cannot both exceed 8 with total 16. The Lean route instead counts blocks of consecutive index numbers and proves the encoding injective and onto. To pick one, enter a zero-based [agreement number](index.html#452). Agreement **452** gives all sixteen joins to labels 13 and 15, eight each.

One fixed device satisfying two minimal agreements would satisfy their pointwise minimum. This forces the two agreements to be identical. A menu offering one mode per minimal agreement serves every feasible request, since it can tighten a slack vector. Hence the exact selection cost is **30 fixed-width bits** if the mode is the only input that names the agreement. See [Registry.menu_iff](Registry.lean) and [Orchard.thirty_bits](Orchard.lean).

That is the cost of selecting an agreement before writing. The current address, the internal work of the writer and the missing part of a past message answer different questions.

## Unresolved

A permanent reader that can choose the sharing order needs between 273 and 423 addresses in the 17-by-17 experiment. Both bounds already imply nine address bits. The exact minimum across all such readers is open here. [The order study](ORDERS.md) explains which versions have sharp answers.
