# The gentlest turn

[Try the seams](index.html) · [One page](example.pdf) · [Mathematical argument](ARGUMENT.md) · [Verification map](MAP.md)

**The smallest turn through any seven of these 62 rounded gaps is approximately 118.874283°.** Travel into the corner along one arm and leave along the other. A straight continuation would cost 0°. The V opens by about 61.125717°.

| Rule | Smallest travel turn | Opening |
| --- | ---: | ---: |
| Choose any seven | 118.874283° | 61.125717° |
| Keep the original seven | 153.194286° | 26.805714° |

The earlier example turned about 153.209112°. Holding its seven positions fixed saves only 0.014827°. The bigger gain comes from changing three positions. All 62 measurements stayed the same.

## See why the bound is sharp

1. Select **Any seven**. The gold arm reaches the only group of four. The blue arm reaches three other cells. The pink arc measures the turn against the straight continuation.
2. Look at row 56 below the slider. The endpoint touches its rounding square exactly at a corner. Try **0.01° less**. The magnified view shows the miss.
3. Choose **Original seven** to keep the old group, or **Previous example** to put the old hinge back. The original and optimized paths are so close that a whole-head drawing cannot reliably separate them.

The slider tests one attempted change with the first arm and corner held still. The proof bounds all corners and both directions at once.

## Where can the corner go?

The free optimum lies outside the overlap lens, but the entire seam fits in the right disk. If we require the corner to remain inside the lens, the original group is forced. It attains the second row of the table. The additional lens restriction uses a separate written reduction and exact computer search. Lean and Rocq prove the two rows of the table.

## What are the assumptions?

The input is the same 62-position table from The fifth gap and One bend. Each reported location represents a **closed square** of side 0.001 disk radius. A touch at the boundary counts. With the recorded centers taken as exact points, one bend can reach only four, so seven would be impossible. No observation of a real flower is used.

The competing shape is a path of two straight finite segments meeting at an endpoint. It may cross gaps without requiring every point along the path to be vacant. See [the proof](ARGUMENT.md) for the exact integer angle comparisons, the connection to continuous geometry and the separate lens experiment.

## Unresolved

[How much of the optimum survives a stricter contact rule?](NEXT.md)
