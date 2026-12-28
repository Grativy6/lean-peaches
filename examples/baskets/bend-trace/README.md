# The bend’s trace

[Explore the sunflower](index.html) · [One page](example.pdf) · [Proof in words](ARGUMENT.md) · [Replay](MAP.md)

**The moving bend traces a short arc of a hyperbola.** No three different positions are collinear. Every optimal seam for a given margin puts its joint in exactly the same place.

Two lines pivot through fixed points. The ingredient that determines the curve is how the lines turn together. In the sunflower experiment the *same* clearance controls both lines. Eliminate that one number, and a quadratic survives.

## A curve with two surprises

1. **Both fixed pivots are on the hyperbola.** One lies on each branch. Neither is reachable as the bend at a permitted clearance. Choose **Hyperbola** to see them.
2. **The arc looks straight.** Choose **Actual arc**. The distance between the endpoints is about 1.194 grid units, yet the largest departure from their chord is less than 1/8,997 of one unit. The small chart enlarges that departure.

A grid unit is one rounding square’s side, or 0.001 of the simulated disk radius. The original field uses 70% overlap, 32° rotation and 62 recorded gaps. The shared bend can sit outside the overlap.

## A test for any point

Use the recorded axes, with y increasing down the screen. First check

~~~text
290x² − 1623xy − 245y² − 198825x + 274110y − 131857839 = 0.
~~~

Then require a positive denominator and recover the remaining square width

~~~text
w = (141336 − 296x − 1282y) / (2x − 2y + 687).
~~~

Exactly the portion with 899/1396 ≤ w ≤ 1 is the path. The clearance is (1 − w)/2. These tests apply to exact coordinates. The abbreviated coordinates displayed in the explorer are for reading.

## Five measured positions

Fit a quadratic to the bend at 0%, 25%, 50%, 75% and 100% of maximum clearance. The exact positions recover the original curve. If we round both coordinates first, the unique fits change.

| Decimal places in grid units | Type through these five rounded points |
| --- | --- |
| 4 | Ellipse |
| 6 | Hyperbola |
| 8 | Ellipse |
| 9 | Hyperbola |

Both proof systems check the strict nearest rounding, the five incidences, a nonzero matrix minor and the conic signs in each example. A successful fit says something about the numbers the reader received. The underlying path is unchanged.

[Lean](lean/Hyperbola.lean) · [Rocq](rocq/Hyperbola.v) · [Rounding in Lean](examples/Rounded.lean) · [Rounding in Rocq](examples/Rounded.v)

## Unresolved

[How much precision would make a wrong classification impossible?](NEXT.md)
