# A permanent reader with 409 addresses

19 December 2026 · Later result in the same local session. [Earlier model](../address-privacy/README.md) · [Order proof](../address-privacy/ORDERS.md) · [Replay](MAP.md)

The periodic reader needs exactly 423 addresses. With freedom to choose a different fixed labeling and to choose the sharing order for each agreement, **409 suffice** for all feasible caps with 17 labels and 17 turns. This improves the earlier upper bound. Optimality is still open.

## The order

Fill any unused shares as in [Turns.criterion](../address-privacy/Turns.lean). There are sixteen labels in the join list, counting repetitions. No label occurs more than eight times.

Sort this list. Pair each item in the lower half with the item eight places farther along. Each pair is strictly increasing. Equality would require nine copies of one label. Visit the pairs from last to first, reading the low label before the high one. Each high label is strictly greater than the next low label, since the lows are nonincreasing.

This is [PairOrder.arrange](PairOrder.lean). The plan may depend on the agreement. The reader below is identical for every agreement.

## The reader

Write the following lists in order. All ranges are inclusive.

| Repetitions | Labels | Slots |
| ---: | --- | ---: |
| 1 | 1 through 16 | 16 |
| 7 | 0 through 16 twice, then 1 through 15 | 343 |
| 1 | 0 through 16 twice | 34 |
| 1 | 1 through 15, then 0 | 16 |

For pair i, counting from zero, use the low label in the full row starting at 16+49i and the high label in the next row starting at 33+49i.

The first block can reach any low label from the opening list. From a low label to its paired high label, the two full rows supply every label because low is strictly smaller than high. Between pairs the last 16 in the high row and the first 0 in the next low row surround **1 through 15**. Those three pieces contain all seventeen labels. This is where seven gaps each save two addresses. The final high row and the last sixteen slots finish the last block.

When several copies of a label are available, use the required endpoints for the two shared labels. The remaining labels have internal positions. [ShortTrack.layout](ShortTrack.lean) gives the choices. [ShortTrack.sufficient](ShortTrack.lean) proves the same `Rotation.supports` predicate as the 423 result. Every address used is less than 409.

## Unresolved

The best length under this permanent-reader promise is now between 273 and 409, inclusive. Nine bits remain necessary and sufficient. The 529 lower bound still applies to a reader required to honor every prescribed order.
