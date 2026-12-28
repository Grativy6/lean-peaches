# The eight readings know the shape. Do they know the team?

[Experiment](index.html) · [Proofs](MAP.md) · [Crab Apples](CRAB-APPLES.md)

## What changed in the handoff?

The [previous census](rocq/CountPetals.v) identifies all 96 minimum quartets up to order. A quartet has a shared set of four x labels, its core. Each member adds a different private label. Their union is the pool of eight. In this study “private” means present in only one row.

The pool and core together determine every row. Two distinct rows recover the core by intersection. Sending just the pool discards which four labels were in the core. The earlier census shows that the pool sometimes determines that choice anyway.

## The exact information bound

Fix a pool and, optionally, one genuine member row. Filter the 96 teams by that evidence. Let m be the number left. Every supplement that recovers the team must have at least m distinct values. Otherwise two teams produce the same evidence and message and the receiver has to give the same answer for different teams.

Conversely, the sender can identify the core from the first two rows, look up its position in the filtered roster, and send that position. The receiver uses the same roster. Thus a b-bit supplement works exactly when m ≤ 2^b. The proof quantifies over possible original row orderings and demands equality of the recovered set of rows. A pool outside the model has no possible teams. The table in the [introduction](README.md) counts only reachable evidence.

The five-way example has local codes 000, 001, 010, 011 and 100. A binary question tree of depth two has at most four leaves as well. Stopping early on an easy branch can change the average number of answers. The formal cost uses fixed-width messages.

## The missing label

In each ambiguous pool U, a single winning five W lies inside it. From the minimum-team result every private label belongs to W. Thus the three labels outside W are common to everyone. Exactly one more label from W must join the core. Any of the five choices works. Every member’s row consists of the common three plus a pair from W.

For U = 447 the winning five is X1, X3, X5, X8 and X9. The remaining three are X2, X4 and X6.

| Extra shared X | Core mask | Local rank | Fixed tag |
|---|---:|---|---|
| X1 | 43 | 000 | 000 |
| X3 | 46 | 001 | 010 |
| X5 | 58 | 010 | 011 |
| X8 | 170 | 011 | 101 |
| X9 | 298 | 100 | 001 |

A member seeing the pair {X1, X3} cannot tell which was common. Either endpoint of that pair could be the center of the four pairs. A different member only sees one of the two. Asking whether they saw X1 gives the missing bit.

The proofs give the count of two after any genuine row and the one-bit bound. The specific rule of asking about the smaller endpoint also has a direct argument above. The [two programs](CRAB-APPLES.md) test that rule. The first row need not have a named owner.

## A permanent code uses all eight values

Suppose a distinguishing label always sends the same tag across the patch. The receiver still has the pool. Consider X1, X2, X3, X5, X7, X8, X10 and X11. Pick any two. Some pool admits teams distinguished by those two labels. Even though those pools vary with the pair, a fixed code must keep every pair apart. Eight values are necessary.

In that order give the eight labels the binary tags 000 through 111. Give X4 and X6 the tag 000, and X9 the tag 001. Both provers check all 96 round trips and the pair witnesses. For a unique pool no tag is needed. The formal total encoder uses a zero sentinel for that case and the receiver may omit the transmission.

This eight-value minimum applies only to a fixed function of the distinguishing label. A pool-specific code can reuse the same five values everywhere. Both fit in three bits.
