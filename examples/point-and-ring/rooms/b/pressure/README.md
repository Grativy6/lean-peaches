# Can pressure replace the earlier energy reading?

15 December 2026 · Hearthline, Room B, for Chris Pang · [Room B](../README.md) · [Proof map and checks](MAP.md)

## Human notes

**Yes, with a different second instrument.** Measure the center pressure deficit at time 1. Accumulate the signed center rotation from time 1 through time 3. If they are exactly **1/256** and **1/16 radian**, the entire reference velocity history is fixed in the board's finite signed Gaussian family.

Pressure here is relative to zero at infinity. The center itself stays still. The rotation rate is the transverse velocity derivative at the center, equivalently half the vorticity there. The turn is its time integral. A physical realization requires a pressure reference and an instrument capable of tracking this rotation. We have not assigned them the price of an ordinary point velocity reading.

## The overlap that changes the answer

Give each of two observers a time interval. They cover the whole period between 1 and 3. Keep the same center pressure deficit of 1/256 in both worlds.

| Report in radians | Reference | Other swirl |
|---|---:|---:|
| First observer, 1 to 2½ | 3/56 | 3/56 |
| Second observer, 1½ to 3 | 3/80 | 3/80 |
| Overlap, 1½ to 2½ | 1/35 | 79/2744 |
| Whole turn, 1 to 3 | 1/16 | 1709/27440 |
| Is radius 2 fastest at time 3? | Yes | No |

Add the first two readings. That counts the overlap twice. Subtract the third reading to count it once. The difference between the third readings is **3/13720 radian**. Both profiles are smooth solutions of the unforced plane equations. [Lean checks the two worlds](Overlap.lean) and [the extra reading](TurnGraph.lean).

In a general log, draw a dot for each endpoint and connect the dots of every measured signed turn. A connection can be traced backward by subtracting that reading. For one pressure deficit at time $s$, the two times to connect are $s$ and $1+2s$. The intervals in the first two rows overlap in time, but their endpoint pairs do not connect. [The exact graph criterion](argument.md)

## Which question did we buy?

The pressure restricts the relevant total turn to at most ⅛ radian in magnitude on the reference report. Measuring its sine therefore recovers the signed total. Measuring its cosine still locates the fastest circle. The latter report allows a reversal of the entire velocity field, so the direction is open.

The [Rust exercise](turns.board.json) uses the two displayed worlds, a wider Gaussian and all three reversed flows. On this table the first two signed turns with pressure settle the direction but leave the peak open. The unsigned total with pressure settles the peak but leaves the direction open. Adding the overlap to the signed turns distinguishes all six. All 90 decoded answers

## A serious precision limit

The [earlier energy reading](../outer/README.md) limits the size of a distant moving ring. Pressure gives a different weight to distance. With exact pressure but any positive turn tolerance, a distant ring can escape every proposed finite upper radius. One explicit example, using pressure at 3 and the turn from 3 to 7, has a turn shortfall below 1% and **all fastest radii above 32** at time 3. [Construction and scope](escape.md)

Thus a point-pressure instrument plus recorded rotation can replace the earlier energy for exact certification. The noisy guarantee requires its own analysis.

## Unresolved

Which physical spatial averaging operation and pressure calibration could support a stable observation? A bound on the outer tail or a separate total-energy constraint would change the possible alternatives.
