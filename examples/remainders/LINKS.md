# Which four?

[Original rows](ORIGINALS.md) · [The finite test](Uncertain.lean) · [Run the examples](check_links.py) · [Nobody said 20](after-one/README.md) · [Proof map](MAP.md)

Five cards read **0, 0, 1, 1, 3**. The two zeros might be copies of one source, or they might be separate. The other three sources are separate. You must choose cards before finding out. One source may later withdraw every reading it supplied, at both desks.

After any such loss, including none, compare the same question at both desks. For **every positive modulus**, is the list empty, is one specific remainder forced, or are several possible? Preserve the forced value too.

| What the sender knows | Smallest selections by card number |
|---|---|
| Separate zeros | 1, 2, 3, 4 |
| Shared zeros | 1, 3, 4, 5 or 2, 3, 4, 5 |
| Either history fits | 1, 2, 3, 4, 5 |

We can know in advance that four cards would suffice **after learning the link**. That tells us nothing about which zero can go.

- Omit 3. If the zeros go together, the remaining full list has 1 and 3. The copy with just the two ones falsely forces 1 modulo 3.
- Omit a zero. If the zeros are separate, the one we kept can leave. The copy now looks entirely odd. Both parities are still present at the original desk.
- Omit either one. Losing the other can make the copy look divisible by 3.

This accounts for every possible omission. The [direct test](check_links.py) also enumerates the selections in each history. A summary computed from the originals is a different object. [Room A’s example](after-one/index.html) lets a receiver answer from a number nobody reported.

## One missing pair costs at most one extra row

Suppose we already have a sufficient selection for the fully grouped description. Restore every original row with a group label already represented in that selection. Any claim challenged by enough separate groups is still protected. If there are too few such groups, the grouped solution had to retain dissent from every one of them. We have now restored all their rows.

The additional cost is at most the number of original rows minus the number of groups. A single uncertain pair among otherwise separate rows therefore costs at most one extra row. The five cards attain this bound. [Expand.price and Expand.one_link](Expand.lean) assume every original is eligible to be kept and one fixed reading.

## A larger uncertainty can cost the whole deck

Take two zeros from separate suppliers and $n$ ones from exactly two other nonempty suppliers. One supplier may leave. Assume $n \geq 2$.

If the split is known, keep one card from each of the four suppliers. Both values survive, and fewer than four cards can lose either value. If the split is unknown, any one of the ones might be its supplier's only card. Omit that card and let the other supplier of ones withdraw. The selection gives only zeros, while the omitted card survives.

[Four.four and Four.every](Four.lean) prove the fixed minimum of four and the necessity of all $n+2$ rows for a single selection. The eligible assignments in this example **all have exactly four suppliers**. The gap comes from not knowing which original came from whom. No empty desk or change in the source count is needed.

### What changes if each supplier must have sent several ones?

Suppose both suppliers of ones have at least $r$ cards, where $1 \le r$ and $2r \le n$. Keep both zeros. Omit any $r-1$ of the ones and you still have a representative from both suppliers. Omit $r$ or more and exactly $r$ of the omissions can be a whole supplier. If the other supplier leaves, you have no remaining one. Any single selection therefore costs **at least $n+3-r$** cards and this bound is attained.

[Quota.threshold and Quota.exact_price](Quota.lean) prove both directions. Knowing a minimum contribution can save cards even without learning who gave which one. With eight ones the price drops from ten to seven as the lower bound rises from one to four.

## A finite way to check unknown links

Start with labels for rows known to leave together. Each such label belongs to a group of possible common origin. The actual partition can split each group in any way that keeps the known labels whole. Different groups must remain separate. An arbitrary number of subgroups is possible. The two-supplier family above is a narrower case.

For each proposed remainder, identify the original rows disagreeing with it. Let $k$ be the loss allowance. One of the following must hold.

1. Every known label with a dissenter still has a dissenter in the selection.
2. More than $k$ different possible-origin groups still contain selected dissenters.

If neither holds, keep one omitted dissenting label separate and join the rest within each group. Withdraw the groups containing the selected dissenters. The omitted one survives. That single separation witnesses the failure. Conversely the first condition keeps someone on every relevant route, and the second forces a survivor in any permitted partition. The impossible remainder 1 modulo 1 also detects an empty desk.

[Uncertain.criterion](Uncertain.lean) uses the finite set of classes generated by [Classes](Classes.lean). [Uncertain.arbitrary](Uncertain.lean) covers every further splitting of a group. No enumeration of partitions is needed. The search over selections can still be large.

[JointTravel](JointTravel.lean) applies this to all destinations and allowances when staying is free, the triangle inequality holds and different stops have positive cost. At a stop and price, credit cheaper rows that can already reach it in time. Solve for a single selection across all possible groupings there. Adding the local minima gives a global minimum. Choosing the cheapest selection for one possible history at a time can fail.

## Replay

From the root with Python 3.10 or newer, run `python3 -B examples/remainders/check_links.py`. The [Mathlib-only setup](../../openai-math/README.md#replay-with-mathlib) supports `python3 -B examples/remainders/replay.py`. The separate [one-removal study](after-one/PROOF.md#what-to-replay) keeps its own pinned build. [Machine-readable questions](links.json) point to the main declarations.

## Unresolved

An actual permission to inspect a source is separate from a hypothetical partition. The minimum contribution theorem concerns two suppliers of ones. Which tests suffice with arbitrary values, unequal supplier limits, or forbidden links inside a group? Splitting off a single label may no longer be permitted.
